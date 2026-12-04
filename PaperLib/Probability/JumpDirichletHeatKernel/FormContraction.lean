module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpEnergyApprox
public import PaperLib.Probability.JumpDirichletHeatKernel.SemigroupForm
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Beurling–Deny Contraction, Monotonicity, and Compact-Lipschitz Form Evaluation

Establishes structural properties of the self-adjoint semigroup quadratic form
`semigroupForm (killedSemigroup hsys hD)` for a jump Hunt heat-kernel system:

1. Exact double-integral Beurling–Deny identity for `semigroupFormApprox`, normal contraction
   decrease (including `posPartLp` and `negPartLp`), and nonnegative domain monotonicity under
   zero extension `extendByZeroLpₗᵢ`.
2. Compactly supported Lipschitz form evaluation and disjoint-support small-time kernel limit.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Beurling–Deny Identity, Normal Contractions, and Nonnegative Domain Monotonicity -/

section BeurlingDenyAndMonotonicity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Integrability of `(x, y) ↦ u x ^ 2 * p t x y` on `D × D` for `u ∈ L²(D)`. -/
lemma integrable_fst_sq_mul_kernel {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u 2 (volume.restrict D)) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.1 ^ 2 * p t q.1 q.2) ((volume.restrict D).prod (volume.restrict D)) := by
  have hmeas_p : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p t q.1 q.2)
      ((volume.restrict D).prod (volume.restrict D)) :=
    (hp.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hmeas_u : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u q.1 ^ 2)
      ((volume.restrict D).prod (volume.restrict D)) :=
    (hu.aestronglyMeasurable.pow 2).comp_fst
  refine ⟨hmeas_u.mul hmeas_p, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hmeas_en : AEMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖u q.1 ^ 2 * p t q.1 q.2‖ₑ)
      ((volume.restrict D).prod (volume.restrict D)) := (hmeas_u.mul hmeas_p).eNorm
  rw [lintegral_prod _ hmeas_en]
  have hinner : ∀ x, ∫⁻ y, ‖u x ^ 2 * p t x y‖ₑ ∂(volume.restrict D) ≤ ‖u x ^ 2‖ₑ := fun x ↦ by
    simp_rw [eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    have hp_int : ∫⁻ y, ‖p t x y‖ₑ ∂(volume.restrict D) ≤ 1 := by
      simp_rw [Real.eNorm_eq_ofReal (hp.nonneg ht x _)]
      rw [← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn ht x)
        (ae_of_all _ fun y ↦ hp.nonneg ht x y)]
      exact ENNReal.ofReal_le_one.mpr (hp.survivalProb_le_one ht x)
    exact (mul_le_mul_right hp_int _).trans_eq (mul_one _)
  refine (lintegral_mono hinner).trans_lt ?_
  have hu2 := hu.integrable_sq.hasFiniteIntegral
  rwa [hasFiniteIntegral_iff_eNorm] at hu2

/-- Integrability of `(x, y) ↦ u y ^ 2 * p t x y` on `D × D` for `u ∈ L²(D)`. -/
lemma integrable_snd_sq_mul_kernel {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u 2 (volume.restrict D)) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.2 ^ 2 * p t q.1 q.2) ((volume.restrict D).prod (volume.restrict D)) := by
  have h1 := integrable_fst_sq_mul_kernel hp ht hu
  have hswap := Measure.measurePreserving_swap
    (μ := volume.restrict D) (ν := volume.restrict D)
  have h2 : Integrable ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.1 ^ 2 * p t q.1 q.2) ∘ Prod.swap) ((volume.restrict D).prod (volume.restrict D)) :=
    (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
  refine h2.congr (ae_of_all _ fun q ↦ ?_)
  dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hp.symm ht q.2 q.1]

/-- Exact Beurling–Deny double-integral identity for the finite-time semigroup quadratic form of
the killed semigroup on an open set `D`. -/
theorem semigroupFormApprox_killed_eq_integral (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (u : Lp ℝ 2 (volume.restrict D)) :
    semigroupFormApprox (killedSemigroup hsys hD) t u =
      (1 / (2 * t)) * ∫ q, (u q.1 - u q.2) ^ 2 * pD D t q.1 q.2
        ∂((volume.restrict D).prod (volume.restrict D)) +
      t⁻¹ * ∫ x in D, u x ^ 2 * (1 - survivalProb (pD D) D t x volume) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hfst := integrable_fst_sq_mul_kernel hp ht (Lp.memLp u)
  have hsnd := integrable_snd_sq_mul_kernel hp ht (Lp.memLp u)
  have hcross := integrable_prod_kernel_mul hp ht (Lp.memLp u) (Lp.memLp u)
  have hu2 : Integrable (fun x ↦ u x ^ 2) (volume.restrict D) := (Lp.memLp u).integrable_sq
  have h1 : ∫ q, u q.1 ^ 2 * pD D t q.1 q.2 ∂((volume.restrict D).prod (volume.restrict D)) =
      ∫ x in D, u x ^ 2 * survivalProb (pD D) D t x volume := by
    rw [integral_prod _ hfst]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul, survivalProb_apply]
  have h2 : ∫ q, u q.2 ^ 2 * pD D t q.1 q.2 ∂((volume.restrict D).prod (volume.restrict D)) =
      ∫ x in D, u x ^ 2 * survivalProb (pD D) D t x volume := by
    rw [← h1, integral_prod _ hsnd, integral_integral_swap hsnd]
    have heq : (∫ y in D, ∫ x in D, u y ^ 2 * pD D t x y) =
        ∫ y in D, ∫ x in D, u y ^ 2 * pD D t y x :=
      integral_congr_ae (ae_of_all _ fun y ↦
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm ht x y]))
    rw [heq, ← integral_prod _ hfst]
  have h3 : ∫ q, pD D t q.1 q.2 * u q.2 * u q.1 ∂((volume.restrict D).prod (volume.restrict D)) =
      ⟪u, (killedSemigroup hsys hD).toStronglyContinuousSemigroup.realOperator t u⟫_ℝ := by
    rw [killedSemigroup_realOperator, L2.inner_def]
    have ht_nn : 0 < ((t.toNNReal : ℝ≥0) : ℝ) := by simpa [Real.coe_toNNReal _ ht.le] using ht
    have hae := coeFn_kernelCLM hp ht_nn u
    have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
    calc ∫ q, pD D t q.1 q.2 * u q.2 * u q.1 ∂((volume.restrict D).prod (volume.restrict D))
        = ∫ x in D, ∫ y in D, pD D t x y * u y * u x := integral_prod _ hcross
      _ = ∫ x in D, (∫ y in D, pD D t x y * u y) * u x :=
          integral_congr_ae (ae_of_all _ fun x ↦ integral_mul_const _ _)
      _ = ∫ x in D, ((kernelCLM hp t.toNNReal u : EuclideanSpace ℝ (Fin d) → ℝ) x) * u x := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with x hx
          rw [hx, hcoe]
      _ = ∫ x in D, ⟪(u : EuclideanSpace ℝ (Fin d) → ℝ) x,
            (kernelCLM hp t.toNNReal u : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ :=
          integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])
  have hsq_exp : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * pD D t q.1 q.2) =
      fun q ↦ (u q.1 ^ 2 * pD D t q.1 q.2 + u q.2 ^ 2 * pD D t q.1 q.2) -
        (2 : ℝ) * (pD D t q.1 q.2 * u q.2 * u q.1) := by
    ext q; ring
  have hadd : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.1 ^ 2 * pD D t q.1 q.2 + u q.2 ^ 2 * pD D t q.1 q.2)
      ((volume.restrict D).prod (volume.restrict D)) := hfst.add hsnd
  have hsq_int : ∫ q, (u q.1 - u q.2) ^ 2 * pD D t q.1 q.2
      ∂((volume.restrict D).prod (volume.restrict D)) =
      2 * (∫ x in D, u x ^ 2 * survivalProb (pD D) D t x volume) -
        2 * ⟪u, (killedSemigroup hsys hD).toStronglyContinuousSemigroup.realOperator t u⟫_ℝ := by
    rw [hsq_exp, integral_sub hadd (hcross.const_mul 2), integral_add hfst hsnd,
      integral_const_mul, h1, h2, h3]
    ring
  have hsurv_int : Integrable (fun x ↦ u x ^ 2 * survivalProb (pD D) D t x volume)
      (volume.restrict D) := by
    have := hfst.integral_prod_left
    exact this.congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [integral_const_mul, survivalProb_apply])
  have hkill : ∫ x in D, u x ^ 2 * (1 - survivalProb (pD D) D t x volume) =
      ⟪u, u⟫_ℝ - ∫ x in D, u x ^ 2 * survivalProb (pD D) D t x volume := by
    have hsplit : (fun x ↦ u x ^ 2 * (1 - survivalProb (pD D) D t x volume)) =
        fun x ↦ u x ^ 2 - u x ^ 2 * survivalProb (pD D) D t x volume := by ext x; ring
    rw [hsplit, integral_sub hu2 hsurv_int, L2.inner_def]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sq])
  rw [semigroupFormApprox_def, inner_sub_right, hsq_int, hkill]
  field_simp [ht.ne']
  ring

/-- On the whole space `Set.univ`, the killing term vanishes by conservativeness, leaving a pure
double integral. -/
theorem semigroupFormApprox_ambient_eq_integral (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {t : ℝ} (ht : 0 < t)
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    semigroupFormApprox (killedSemigroup hsys isOpen_univ) t u =
      (1 / (2 * t)) * ∫ q, (u q.1 - u q.2) ^ 2 * p t q.1 q.2
        ∂((volume.restrict Set.univ).prod (volume.restrict Set.univ)) := by
  rw [semigroupFormApprox_killed_eq_integral hsys isOpen_univ ht u, hsys.killedFamily.pD_univ]
  have h0 : ∫ x in (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      u x ^ 2 * (1 - survivalProb p Set.univ t x volume) = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hsys.killedFamily.conservative ht x, sub_self, mul_zero]
    rfl
  rw [h0, mul_zero, add_zero]

/-- Postcomposition of an `L²(D)` function by a normal contraction `φ` (`φ 0 = 0`, 1-Lipschitz). -/
noncomputable def compNormalContractionLp {D : Set (EuclideanSpace ℝ (Fin d))}
    (φ : ℝ → ℝ) (hφ : IsNormalContraction φ) (u : Lp ℝ 2 (volume.restrict D)) :
    Lp ℝ 2 (volume.restrict D) :=
  MemLp.toLp (φ ∘ (u : EuclideanSpace ℝ (Fin d) → ℝ)) <| by
    have habs := (isNormalContraction_iff_abs_sub_le φ).mp hφ
    refine (Lp.memLp u).mono (hφ.2.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      (ae_of_all _ fun x ↦ ?_)
    simpa only [Function.comp_apply, Real.norm_eq_abs, habs.1, sub_zero] using habs.2 (u x) 0

lemma coeFn_compNormalContractionLp {D : Set (EuclideanSpace ℝ (Fin d))}
    (φ : ℝ → ℝ) (hφ : IsNormalContraction φ) (u : Lp ℝ 2 (volume.restrict D)) :
    (compNormalContractionLp φ hφ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
      φ ∘ (u : EuclideanSpace ℝ (Fin d) → ℝ) :=
  MemLp.coeFn_toLp _

@[simp] lemma compNormalContractionLp_zero {D : Set (EuclideanSpace ℝ (Fin d))}
    (φ : ℝ → ℝ) (hφ : IsNormalContraction φ) :
    compNormalContractionLp φ hφ (0 : Lp ℝ 2 (volume.restrict D)) = 0 := by
  ext1
  filter_upwards [coeFn_compNormalContractionLp φ hφ (0 : Lp ℝ 2 (volume.restrict D)),
    Lp.coeFn_zero ℝ 2 (volume.restrict D)] with x hx h0
  simp only [Function.comp_apply, Pi.zero_apply] at hx h0 ⊢
  rw [hx, h0, hφ.1]

/-- Positive part `u⁺ = max u 0` in `L²(D)`. -/
noncomputable def posPartLp {D : Set (EuclideanSpace ℝ (Fin d))}
    (u : Lp ℝ 2 (volume.restrict D)) : Lp ℝ 2 (volume.restrict D) :=
  compNormalContractionLp (fun r : ℝ ↦ max r 0) isNormalContraction_posPart u

lemma posPartLp_def {D : Set (EuclideanSpace ℝ (Fin d))} (u : Lp ℝ 2 (volume.restrict D)) :
    posPartLp u = compNormalContractionLp (fun r : ℝ ↦ max r 0) isNormalContraction_posPart u := rfl

/-- Negative part `u⁻ = max (-u) 0` in `L²(D)`. -/
noncomputable def negPartLp {D : Set (EuclideanSpace ℝ (Fin d))}
    (u : Lp ℝ 2 (volume.restrict D)) : Lp ℝ 2 (volume.restrict D) :=
  compNormalContractionLp (fun r : ℝ ↦ max (-r) 0) isNormalContraction_negPart u

lemma negPartLp_def {D : Set (EuclideanSpace ℝ (Fin d))} (u : Lp ℝ 2 (volume.restrict D)) :
    negPartLp u =
      compNormalContractionLp (fun r : ℝ ↦ max (-r) 0) isNormalContraction_negPart u := rfl

lemma coeFn_posPartLp {D : Set (EuclideanSpace ℝ (Fin d))} (u : Lp ℝ 2 (volume.restrict D)) :
    (posPartLp u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] fun x ↦ max (u x) 0 :=
  coeFn_compNormalContractionLp _ _ u

lemma coeFn_negPartLp {D : Set (EuclideanSpace ℝ (Fin d))} (u : Lp ℝ 2 (volume.restrict D)) :
    (negPartLp u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] fun x ↦ max (-u x) 0 :=
  coeFn_compNormalContractionLp _ _ u

@[simp] lemma posPartLp_zero {D : Set (EuclideanSpace ℝ (Fin d))} :
    posPartLp (0 : Lp ℝ 2 (volume.restrict D)) = 0 :=
  compNormalContractionLp_zero _ _

@[simp] lemma negPartLp_zero {D : Set (EuclideanSpace ℝ (Fin d))} :
    negPartLp (0 : Lp ℝ 2 (volume.restrict D)) = 0 :=
  compNormalContractionLp_zero _ _

lemma posPartLp_nonneg_ae {D : Set (EuclideanSpace ℝ (Fin d))}
    (u : Lp ℝ 2 (volume.restrict D)) :
    0 ≤ᵐ[volume.restrict D] (posPartLp u : EuclideanSpace ℝ (Fin d) → ℝ) := by
  filter_upwards [coeFn_posPartLp u] with x hx
  rw [hx]; exact le_max_right _ _

lemma negPartLp_nonneg_ae {D : Set (EuclideanSpace ℝ (Fin d))}
    (u : Lp ℝ 2 (volume.restrict D)) :
    0 ≤ᵐ[volume.restrict D] (negPartLp u : EuclideanSpace ℝ (Fin d) → ℝ) := by
  filter_upwards [coeFn_negPartLp u] with x hx
  rw [hx]; exact le_max_right _ _

lemma posPartLp_sub_negPartLp {D : Set (EuclideanSpace ℝ (Fin d))}
    (u : Lp ℝ 2 (volume.restrict D)) :
    posPartLp u - negPartLp u = u := by
  ext1
  filter_upwards [Lp.coeFn_sub (posPartLp u) (negPartLp u),
    coeFn_posPartLp u, coeFn_negPartLp u] with x hsub hpos hneg
  simp only [Pi.sub_apply] at hsub ⊢
  rw [hsub, hpos, hneg]
  rcases le_total 0 (u x) with h | h
  · simp [h]
  · simp [h]

/-- Every normal contraction decreases the finite-time semigroup quadratic form. -/
theorem semigroupFormApprox_killed_comp_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (φ : ℝ → ℝ) (hφ : IsNormalContraction φ) (u : Lp ℝ 2 (volume.restrict D)) :
    semigroupFormApprox (killedSemigroup hsys hD) t (compNormalContractionLp φ hφ u) ≤
      semigroupFormApprox (killedSemigroup hsys hD) t u := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hφ_abs := (isNormalContraction_iff_abs_sub_le φ).mp hφ
  set v := compNormalContractionLp φ hφ u
  rw [semigroupFormApprox_killed_eq_integral hsys hD ht v,
    semigroupFormApprox_killed_eq_integral hsys hD ht u]
  have hint_sq : ∀ w : Lp ℝ 2 (volume.restrict D),
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (w q.1 - w q.2) ^ 2 * pD D t q.1 q.2) ((volume.restrict D).prod (volume.restrict D)) :=
    fun w ↦ by
      have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (w q.1 - w q.2) ^ 2 * pD D t q.1 q.2) =
          fun q ↦ (w q.1 ^ 2 * pD D t q.1 q.2 + w q.2 ^ 2 * pD D t q.1 q.2) -
            (2 : ℝ) * (pD D t q.1 q.2 * w q.2 * w q.1) := by ext q; ring
      rw [heq]
      exact ((integrable_fst_sq_mul_kernel hp ht (Lp.memLp w)).add
        (integrable_snd_sq_mul_kernel hp ht (Lp.memLp w))).sub
        ((integrable_prod_kernel_mul hp ht (Lp.memLp w) (Lp.memLp w)).const_mul 2)
  have hint_kill : ∀ w : Lp ℝ 2 (volume.restrict D),
      Integrable (fun x ↦ w x ^ 2 * (1 - survivalProb (pD D) D t x volume))
        (volume.restrict D) := fun w ↦ by
    have hsurv : Integrable (fun x ↦ w x ^ 2 * survivalProb (pD D) D t x volume)
        (volume.restrict D) :=
      (integrable_fst_sq_mul_kernel hp ht (Lp.memLp w)).integral_prod_left.congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [integral_const_mul, survivalProb_apply])
    exact ((Lp.memLp w).integrable_sq.sub hsurv).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have hae := coeFn_compNormalContractionLp φ hφ u
  have hprod_ae : ∀ᵐ q ∂((volume.restrict D).prod (volume.restrict D)),
      v q.1 = φ (u q.1) ∧ v q.2 = φ (u q.2) :=
    (Measure.quasiMeasurePreserving_fst.ae hae).and (Measure.quasiMeasurePreserving_snd.ae hae)
  have hterm1 : ∫ q, (v q.1 - v q.2) ^ 2 * pD D t q.1 q.2
      ∂((volume.restrict D).prod (volume.restrict D)) ≤
      ∫ q, (u q.1 - u q.2) ^ 2 * pD D t q.1 q.2
        ∂((volume.restrict D).prod (volume.restrict D)) := by
    refine integral_mono_ae (hint_sq v) (hint_sq u) ?_
    filter_upwards [hprod_ae] with q ⟨h1, h2⟩
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_right ?_ (hp.nonneg ht q.1 q.2)
    have habs := hφ_abs.2 (u q.1) (u q.2)
    nlinarith [sq_abs (φ (u q.1) - φ (u q.2)), sq_abs (u q.1 - u q.2),
      abs_nonneg (φ (u q.1) - φ (u q.2)), abs_nonneg (u q.1 - u q.2)]
  have hterm2 : ∫ x in D, v x ^ 2 * (1 - survivalProb (pD D) D t x volume) ≤
      ∫ x in D, u x ^ 2 * (1 - survivalProb (pD D) D t x volume) := by
    refine integral_mono_ae (hint_kill v) (hint_kill u) ?_
    filter_upwards [hae] with x hx
    rw [hx]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hp.survivalProb_le_one ht x))
    have habs : |φ (u x)| ≤ |u x| := by simpa only [hφ_abs.1, sub_zero] using hφ_abs.2 (u x) 0
    dsimp only [Function.comp_apply]
    nlinarith [sq_abs (φ (u x)), sq_abs (u x), abs_nonneg (φ (u x)), abs_nonneg (u x)]
  gcongr

/-- Normal contractions preserve `semigroupFormDom` and decrease `semigroupForm`. -/
theorem semigroupForm_killed_comp_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (φ : ℝ → ℝ) (hφ : IsNormalContraction φ) {u : Lp ℝ 2 (volume.restrict D)}
    (hu : u ∈ semigroupFormDom (killedSemigroup hsys hD)) :
    compNormalContractionLp φ hφ u ∈ semigroupFormDom (killedSemigroup hsys hD) ∧
      semigroupForm (killedSemigroup hsys hD) (compNormalContractionLp φ hφ u) ≤
        semigroupForm (killedSemigroup hsys hD) u := by
  have hdom : compNormalContractionLp φ hφ u ∈ semigroupFormDom (killedSemigroup hsys hD) := by
    refine ⟨semigroupForm (killedSemigroup hsys hD) u, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (semigroupFormApprox_killed_comp_le hsys hD ht φ hφ u).trans
      (semigroupFormApprox_le_semigroupForm hu ht)
  refine ⟨hdom, ?_⟩
  rw [semigroupForm_def]
  refine csSup_le ⟨semigroupFormApprox (killedSemigroup hsys hD) 1 _, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (semigroupFormApprox_killed_comp_le hsys hD ht φ hφ u).trans
    (semigroupFormApprox_le_semigroupForm hu ht)

/-- Nonnegative domain monotonicity: extending a nonnegative `u ∈ L²(D)` by zero to `ℝᵈ` decreases
the finite-time semigroup quadratic form. -/
theorem semigroupFormApprox_ambient_extendByZero_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    {u : Lp ℝ 2 (volume.restrict D)}
    (hu0 : 0 ≤ᵐ[volume.restrict D] (u : EuclideanSpace ℝ (Fin d) → ℝ)) :
    semigroupFormApprox (killedSemigroup hsys isOpen_univ) t
        (TauCeti.extendByZeroLpₗᵢ ℝ volume hD.nullMeasurableSet (subset_univ D) u) ≤
      semigroupFormApprox (killedSemigroup hsys hD) t u := by
  set uExt := TauCeti.extendByZeroLpₗᵢ ℝ volume hD.nullMeasurableSet (subset_univ D) u
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  rw [semigroupFormApprox_def, semigroupFormApprox_def, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, LinearIsometry.norm_map]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
  refine sub_le_sub_left ?_ _
  have h_inner : ∀ {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
      (w : Lp ℝ 2 (volume.restrict U)),
      ⟪w, (killedSemigroup hsys hU).toStronglyContinuousSemigroup.realOperator t w⟫_ℝ =
        ∫ q, pD U t q.1 q.2 * w q.2 * w q.1
          ∂((volume.restrict U).prod (volume.restrict U)) := fun hU w ↦ by
    have hpU := hsys.killedFamily.isSymmetricSubMarkovDensity hU
    have ht_nn : 0 < ((t.toNNReal : ℝ≥0) : ℝ) := by simpa [Real.coe_toNNReal _ ht.le] using ht
    have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
    rw [killedSemigroup_realOperator, L2.inner_def,
      integral_prod _ (integrable_prod_kernel_mul hpU ht (Lp.memLp w) (Lp.memLp w))]
    have hae := coeFn_kernelCLM hpU ht_nn w
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, hcoe, RCLike.inner_apply, conj_trivial, ← integral_mul_const]
  rw [h_inner hD u, h_inner isOpen_univ uExt, hsys.killedFamily.pD_univ]
  have hprod_ext : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2 * uExt q.2 * uExt q.1) =ᵐ[(volume.restrict Set.univ).prod
        (volume.restrict Set.univ)]
      (D ×ˢ D).indicator (fun q ↦ p t q.1 q.2 * u q.2 * u q.1) := by
    have hae := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hD.nullMeasurableSet (subset_univ D) u
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
      Measure.quasiMeasurePreserving_snd.ae hae] with q h1 h2
    rw [h1, h2]
    by_cases hxD : q.1 ∈ D <;> by_cases hyD : q.2 ∈ D <;> simp [Set.indicator, hxD, hyD]
  rw [integral_congr_ae hprod_ext,
    integral_indicator (hD.measurableSet.prod hD.measurableSet),
    ← Measure.prod_restrict,
    Measure.restrict_restrict_of_subset (subset_univ D)]
  have hint_p : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2 * u q.2 * u q.1) ((volume.restrict D).prod (volume.restrict D)) := by
    have h0 := integrable_prod_kernel_mul hp ht (Lp.memLp uExt) (Lp.memLp uExt)
    have h0' : Integrable ((D ×ˢ D).indicator (fun q : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ p t q.1 q.2 * u q.2 * u q.1))
        ((volume.restrict Set.univ).prod (volume.restrict Set.univ)) := h0.congr hprod_ext
    rw [integrable_indicator_iff (hD.measurableSet.prod hD.measurableSet), IntegrableOn,
      ← Measure.prod_restrict,
      Measure.restrict_restrict_of_subset (subset_univ D)] at h0'
    exact h0'
  refine integral_mono_ae (integrable_prod_kernel_mul hpD ht (Lp.memLp u) (Lp.memLp u)) hint_p ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu0,
    Measure.quasiMeasurePreserving_snd.ae hu0] with q hx hy
  have hle := hsys.killedFamily.le_ambient hD ht q.1 q.2
  nlinarith [mul_nonneg hy hx]

/-- Nonnegative zero extension maps `semigroupFormDom` on `D` into the whole-space form domain
without increasing energy. -/
theorem semigroupForm_ambient_extendByZero_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u : Lp ℝ 2 (volume.restrict D)}
    (hu0 : 0 ≤ᵐ[volume.restrict D] (u : EuclideanSpace ℝ (Fin d) → ℝ))
    (hu : u ∈ semigroupFormDom (killedSemigroup hsys hD)) :
    TauCeti.extendByZeroLpₗᵢ ℝ volume hD.nullMeasurableSet (subset_univ D) u ∈
        semigroupFormDom (killedSemigroup hsys isOpen_univ) ∧
      semigroupForm (killedSemigroup hsys isOpen_univ)
          (TauCeti.extendByZeroLpₗᵢ ℝ volume hD.nullMeasurableSet (subset_univ D) u) ≤
        semigroupForm (killedSemigroup hsys hD) u := by
  have hdom : TauCeti.extendByZeroLpₗᵢ ℝ volume hD.nullMeasurableSet (subset_univ D) u ∈
      semigroupFormDom (killedSemigroup hsys isOpen_univ) := by
    refine ⟨semigroupForm (killedSemigroup hsys hD) u, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (semigroupFormApprox_ambient_extendByZero_le hsys hD ht hu0).trans
      (semigroupFormApprox_le_semigroupForm hu ht)
  refine ⟨hdom, ?_⟩
  rw [semigroupForm_def]
  refine csSup_le ⟨semigroupFormApprox (killedSemigroup hsys isOpen_univ) 1 _, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (semigroupFormApprox_ambient_extendByZero_le hsys hD ht hu0).trans
    (semigroupFormApprox_le_semigroupForm hu ht)

end BeurlingDenyAndMonotonicity

/-! ### 2. Compactly Supported Lipschitz Functions and Disjoint Kernel Limits -/

section CcLipAndKernelLimit

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Every continuous compactly supported function belongs to `L²(volume.restrict D)`. -/
lemma memLp_two_of_continuous_hasCompactSupport {D : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u) (hu_supp : HasCompactSupport u) :
    MemLp u 2 (volume.restrict D) := by
  have hsq : Integrable (fun x ↦ u x ^ 2) volume :=
    (hu_cont.pow 2).integrable_of_hasCompactSupport (hu_supp.comp_left (zero_pow two_ne_zero))
  have hmem : MemLp u 2 volume :=
    (memLp_two_iff_integrable_sq hu_cont.aestronglyMeasurable).mpr hsq
  exact hmem.restrict D

/-- Exact identity for `semigroupFormApprox` on compactly supported Lipschitz functions in `D`. -/
lemma semigroupFormApprox_killed_ccLip_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    {K_u : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hu_lip : LipschitzWith K_u u) :
    semigroupFormApprox (killedSemigroup hsys hD) t
        ((memLp_two_of_continuous_hasCompactSupport hu_lip.continuous hu_supp).toLp u) =
      t⁻¹ * ∫ x in D, u x * (u x - ∫ y in D, pD D t x y * u y) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hmem := memLp_two_of_continuous_hasCompactSupport (D := D) hu_lip.continuous hu_supp
  set uLp := hmem.toLp u
  rw [semigroupFormApprox_def, L2.inner_def]
  congr 1
  have ht_nn : 0 < ((t.toNNReal : ℝ≥0) : ℝ) := by simpa [Real.coe_toNNReal _ ht.le] using ht
  have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
  have hu_ae : (uLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] u := hmem.coeFn_toLp
  have hPu_ae := coeFn_kernelCLM hp ht_nn uLp
  have hsub_ae := Lp.coeFn_sub uLp
    ((killedSemigroup hsys hD).toStronglyContinuousSemigroup.realOperator t uLp)
  refine integral_congr_ae ?_
  filter_upwards [hu_ae, hPu_ae, hsub_ae] with x hx hPx hsub
  rw [killedSemigroup_realOperator] at hsub ⊢
  simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial] at hsub ⊢
  rw [hsub, hx, hPx, hcoe]
  have hint_eq : ∫ y in D, pD D t x y * uLp y = ∫ y in D, pD D t x y * u y := by
    refine integral_congr_ae ?_
    filter_upwards [hu_ae] with y hy
    rw [hy]
  rw [hint_eq]
  ring

/-- Every compactly supported Lipschitz function with `tsupport u ⊆ D` lies in `semigroupFormDom`
on `D` with exact quadratic form `(1 / 2) * ℰ_{ℝᵈ}(u, u)`. -/
theorem semigroupForm_killed_ccLip (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {K_u : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hu_lip : LipschitzWith K_u u) (hu_D : tsupport u ⊆ D) :
    (memLp_two_of_continuous_hasCompactSupport hu_lip.continuous hu_supp).toLp u ∈
        semigroupFormDom (killedSemigroup hsys hD) ∧
      semigroupForm (killedSemigroup hsys hD)
          ((memLp_two_of_continuous_hasCompactSupport hu_lip.continuous hu_supp).toLp u) =
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
  have hlim := hsys.tendsto_dirichletForm hD hu_supp hu_supp hu_lip hu_lip hu_D hu_D
  refine semigroupForm_eq_of_tendsto (killedSemigroup_inner_comm hsys hD) ?_
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (semigroupFormApprox_killed_ccLip_eq hsys hD ht hu_supp hu_lip).symm

private lemma exists_pos_dist_of_disjoint_compact
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ δ > 0, ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ ‖x - y‖ := by
  obtain ⟨δ, hδ, hsub⟩ :=
    hK₁.exists_cthickening_subset_open hK₂.isClosed.isOpen_compl hdisj.subset_compl_right
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : y ∈ Metric.cthickening δ K₁ :=
    Metric.mem_cthickening_of_dist_le y x δ K₁ hx (by rw [dist_eq_norm, norm_sub_rev]; exact hlt.le)
  exact hsub hmem hy

/-- Product integrability of `f x * g y * J(x, y)` for continuous compactly supported functions
with disjoint topological supports. -/
lemma integrable_disjoint_ccLip_mul_jumpKernel (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {φ_A φ_B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_cont : Continuous φ_A) (hB_cont : Continuous φ_B)
    (hA_supp : HasCompactSupport φ_A) (hB_supp : HasCompactSupport φ_B)
    (hdisj : Disjoint (tsupport φ_A) (tsupport φ_B)) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ_A q.1 * φ_B q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_dist_of_disjoint_compact hA_supp.isCompact hB_supp.isCompact
    hdisj
  obtain ⟨L₃, _, _, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  have hJM : ∀ x y, |φ_A x * φ_B y * stableLikeJumpKernel β α ψ κ x y| ≤
      (L₃ * δ ^ (-(d : ℝ) - α)) * |φ_A x| * |φ_B y| := fun x y ↦ by
    by_cases hAx : φ_A x = 0
    · simp [hAx]
    by_cases hBy : φ_B y = 0
    · simp [hBy]
    have hxy : δ ≤ ‖x - y‖ := hdist x (subset_tsupport _ (Function.mem_support.mpr hAx))
      y (subset_tsupport _ (Function.mem_support.mpr hBy))
    have hj : stableLikeRadialProfile β d α ψ ‖x - y‖ ≤ δ ^ (-(d : ℝ) - α) :=
      (stableLikeRadialProfile_le_rpow d α hadm.hasTemperingProfile (hδ.trans_le hxy)).trans
        (Real.rpow_le_rpow_of_nonpos hδ hxy
          (by linarith [hadm.alpha_pos, Nat.cast_nonneg (α := ℝ) d]))
    have hJ_le : stableLikeJumpKernel β α ψ κ x y ≤ L₃ * δ ^ (-(d : ℝ) - α) :=
      (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).2.trans
        (mul_le_mul_of_nonneg_left hj hκ.L₃_pos.le)
    have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff x y
    rw [abs_mul, abs_mul, abs_of_nonneg hJ_nn]
    have hmul_nn : 0 ≤ |φ_A x| * |φ_B y| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc |φ_A x| * |φ_B y| * stableLikeJumpKernel β α ψ κ x y
        ≤ |φ_A x| * |φ_B y| * (L₃ * δ ^ (-(d : ℝ) - α)) :=
          mul_le_mul_of_nonneg_left hJ_le hmul_nn
      _ = L₃ * δ ^ (-(d : ℝ) - α) * |φ_A x| * |φ_B y| := by ring
  have hA_int : Integrable (fun x ↦ |φ_A x|) volume :=
    hA_cont.abs.integrable_of_hasCompactSupport hA_supp.abs
  have hB_int : Integrable (fun y ↦ |φ_B y|) volume :=
    hB_cont.abs.integrable_of_hasCompactSupport hB_supp.abs
  have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (L₃ * δ ^ (-(d : ℝ) - α)) * |φ_A q.1| * |φ_B q.2|) (volume.prod volume) :=
    (hA_int.const_mul (L₃ * δ ^ (-(d : ℝ) - α))).mul_prod hB_int
  have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ_A q.1 * φ_B q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    ((hA_cont.measurable.comp measurable_fst).mul (hB_cont.measurable.comp measurable_snd)).mul
      (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff)
  exact hdom.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hJM q.1 q.2)

/-- Disjoint-support small-time kernel limit: for compactly supported Lipschitz `φ_A, φ_B` with
disjoint topological supports, `t⁻¹ ∬ φ_A(x) φ_B(y) p(t, x, y) dy dx → ∬ φ_A(x) φ_B(y) J(x, y)`. -/
theorem tendsto_disjoint_ccLip_kernel_integral (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {K_A K_B : ℝ≥0} {φ_A φ_B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_supp : HasCompactSupport φ_A) (hB_supp : HasCompactSupport φ_B)
    (hA_lip : LipschitzWith K_A φ_A) (hB_lip : LipschitzWith K_B φ_B)
    (hdisj : Disjoint (tsupport φ_A) (tsupport φ_B)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ x, ∫ y, φ_A x * φ_B y * p t x y)
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ x, ∫ y, φ_A x * φ_B y * stableLikeJumpKernel β α ψ κ x y)) := by
  have hmul_zero : ∀ x, φ_A x * φ_B x = 0 := fun x ↦ by
    by_cases hA : φ_A x = 0
    · simp [hA]
    · have hxB : x ∉ tsupport φ_B :=
        Set.disjoint_left.mp hdisj (subset_tsupport _ (Function.mem_support.mpr hA))
      have hB : φ_B x = 0 := by
        by_contra hne
        exact hxB (subset_tsupport _ (Function.mem_support.mpr hne))
      simp [hB]
  have hlim := (hsys.tendsto_dirichletForm_ambient hA_supp hB_supp hA_lip hB_lip).neg
  have hE_eq : -((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ φ_A φ_B) =
      ∫ x, ∫ y, φ_A x * φ_B y * stableLikeJumpKernel β α ψ κ x y := by
    have hA_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible Set.univ
      hA_supp hA_lip
    have hB_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible Set.univ
      hB_supp hB_lip
    have hint_E : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (φ_A q.1 - φ_A q.2) * (φ_B q.1 - φ_B q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2)
        (volume.prod volume) := by
      have := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain
        hsys.admissible.hasTemperingProfile hsys.admissible.hasEllipticHolderJumpCoeff hA_dom hB_dom
      simpa [univ_prod_univ, integrableOn_univ] using this
    have hint_AB := integrable_disjoint_ccLip_mul_jumpKernel hsys.admissible
      hA_lip.continuous hB_lip.continuous hA_supp hB_supp hdisj
    have hint_BA : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ_A q.2 * φ_B q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
      have hswap := Measure.measurePreserving_swap
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      have h2 := (hswap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_AB
      refine h2.congr (ae_of_all _ fun q ↦ ?_)
      dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      rw [stableLikeJumpKernel_symm hsys.admissible.hasEllipticHolderJumpCoeff.symm q.2 q.1]
    have hswap_eq : ∫ q, φ_A q.2 * φ_B q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) =
        ∫ q, φ_A q.1 * φ_B q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
      rw [integral_prod _ hint_BA, integral_integral_swap hint_BA, integral_prod _ hint_AB]
      refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
      dsimp only
      rw [stableLikeJumpKernel_symm hsys.admissible.hasEllipticHolderJumpCoeff.symm y x]
    have hE_prod : nonlocalEuclideanDirichletForm β α ψ κ Set.univ φ_A φ_B =
        ∫ q, (φ_A q.1 - φ_A q.2) * (φ_B q.1 - φ_B q.2) *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
      rw [nonlocalEuclideanDirichletForm_def, integral_prod _ hint_E]
      simp
    have hexp : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (φ_A q.1 - φ_A q.2) * (φ_B q.1 - φ_B q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2) =
        fun q ↦ -(φ_A q.1 * φ_B q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
          φ_A q.2 * φ_B q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by
      ext ⟨x, y⟩
      have h1 := hmul_zero x
      have h2 := hmul_zero y
      linear_combination (h1 + h2) * stableLikeJumpKernel β α ψ κ x y
    rw [hE_prod, hexp, integral_neg, integral_add hint_AB hint_BA, hswap_eq,
      integral_prod _ hint_AB]
    ring
  rw [hE_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
  have hrew : ∫ x, φ_A x * (φ_B x - ∫ y, p t x y * φ_B y) =
      -(∫ x, ∫ y, φ_A x * φ_B y * p t x y) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mul_sub, hmul_zero x, zero_sub, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; ring
  rw [hrew]
  ring

/-- Semigroup contraction monotonicity for `semigroupForm` and `semigroupFormDom`. -/
lemma semigroupForm_realOperator_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : TauCeti.Semigroups.ContractionSemigroup H}
    (hsymm : ∀ t : ℝ, ∀ x y : H,
      ⟪S.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
        ⟪x, S.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ)
    {s : ℝ} (hs : 0 ≤ s) {u : H} (hu : u ∈ semigroupFormDom S) :
    S.toStronglyContinuousSemigroup.realOperator s u ∈ semigroupFormDom S ∧
      semigroupForm S (S.toStronglyContinuousSemigroup.realOperator s u) ≤ semigroupForm S u := by
  have hdom : S.toStronglyContinuousSemigroup.realOperator s u ∈ semigroupFormDom S := by
    refine ⟨semigroupForm S u, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (semigroupFormApprox_realOperator_le hsymm hs ht u).trans
      (semigroupFormApprox_le_semigroupForm hu ht)
  refine ⟨hdom, ?_⟩
  rw [semigroupForm_def]
  refine csSup_le ⟨semigroupFormApprox S 1 _, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (semigroupFormApprox_realOperator_le hsymm hs ht u).trans
    (semigroupFormApprox_le_semigroupForm hu ht)

end CcLipAndKernelLimit

end ProbabilityTheory
