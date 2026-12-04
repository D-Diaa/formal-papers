module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiGibbsGaussian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Spherical Parisi Saddle Convergence for Arbitrary Lifting Depth

This module proves the asymptotic spherical Parisi saddle-point convergence
`tendsto_sflRdtSphPhi_of_tendsto` for stationarized fully lifted random duality theory (sfl RDT)
at arbitrary lifting depth `d : ℕ` across both signs `s = 1` and `s = -1`:

1. **Radial derivative and negative-branch concavity (`hasDerivAt_sflRdtSphQuad`)**: exact
   derivative of `γ ↦ sflRdtSphQuad α d p c γ s` expressed via `parisiGibbsQuadSum`,
   antitonicity of the `s = -1` derivative on `(0, ∞)`, and global maximality
   `sflRdtSphQuad_le_max_of_hasDerivAt_neg` at any stationary point `γSq > 0`.
2. **General-`d` spherical saddle convergence (`tendsto_sflRdtSphPhi_of_tendsto`)**:
   - for `s = 1`, by `parisiCascadeSeq_sub_le_parisiGibbsIntegral`, product Gibbs factorization,
     and fourth-moment concentration at stationary `γSq`;
   - for `s = -1`, by a finite tangent-slab grid on `[0, M]` together with a constant tail,
     `parisiCascadeSeq_le_sum_log_add_sup`, `L¹` norm-squared fluctuation concentration, and
     concavity maximality `sflRdtSphQuad_le_max_of_hasDerivAt_neg`.

## Main declarations

All public declarations below live in namespace `ProbabilityTheory`:

* `hasDerivAt_sflRdtSphQuad`, `antitoneOn_sflRdtSphQuad_deriv_neg`,
  `sflRdtSphQuad_le_max_of_hasDerivAt_neg`.
* `tendsto_sflRdtSphPhi_of_tendsto`, `tendsto_sflRdtSphPhi_const`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Radial derivative and concavity of `sflRdtSphQuad` -/

section QuadDerivative

private lemma sflRdtSphQuad_apply (α : ℝ) (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq s : ℝ) :
    sflRdtSphQuad α d p c γSq s =
      s * γSq + α * (parisiThetaLogSum (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c) +
        p (Fin.castSucc (Fin.last d)) /
          (2 * parisiThetaSeq (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c))) := rfl

private lemma sflRdtSphPhi_apply (d m n : ℕ) (p c : Fin (d + 2) → ℝ) (s : ℝ) :
    sflRdtSphPhi d m n p c s =
      (n : ℝ)⁻¹ * sflRdtPhi d m n c (fun u ↦ s * √(n : ℝ) * ‖sflRdtUVec p (fun k ↦ (u k).1)‖) :=
  rfl

private lemma hasDerivAt_parisiThetaSeq_fst {r : ℕ} (θ : ℝ) (a m : Fin r → ℝ) :
    HasDerivAt (fun x ↦ parisiThetaSeq x a m) 1 θ := by
  simp_rw [parisiThetaSeq_eq_sub_sum]
  exact (hasDerivAt_id θ).sub_const _

private lemma hasDerivAt_parisiThetaLogSum :
    ∀ {r : ℕ} (θ : ℝ) (a m : Fin r → ℝ),
      (∀ i, m i ≠ 0) → ParisiThetaAdmissible θ a m →
      HasDerivAt (fun x ↦ parisiThetaLogSum x a m) (-(1 / 2 : ℝ) * parisiGibbsQuadSum θ a m) θ
  | 0, θ, a, m, _, _ => by
      simp only [parisiThetaLogSum_zero, parisiGibbsQuadSum_zero, mul_zero]
      exact hasDerivAt_const θ 0
  | r + 1, θ, a, m, hm, hadm => by
      let a' := fun i : Fin r ↦ a i.succ
      let m' := fun i : Fin r ↦ m i.succ
      let Θs := parisiThetaSeq θ a m
      let Θr := parisiThetaSeq θ a' m'
      have hΘr : Θr ≠ 0 := parisiThetaSeq_ne_zero_of_admissible hadm.1
      have hratio_pos : 0 < Θs / Θr := hadm.2
      have hΘs : Θs ≠ 0 := fun h0 ↦ hratio_pos.ne' (div_eq_zero_iff.mpr (Or.inl h0))
      have ih := hasDerivAt_parisiThetaLogSum θ a' m' (fun i ↦ hm i.succ) hadm.1
      have hdiv : HasDerivAt (fun x ↦ parisiThetaSeq x a m / parisiThetaSeq x a' m')
          ((1 * Θr - Θs * 1) / Θr ^ 2) θ :=
        (hasDerivAt_parisiThetaSeq_fst θ a m).div
          (hasDerivAt_parisiThetaSeq_fst θ a' m') hΘr
      have hlog : HasDerivAt (fun x ↦ Real.log (parisiThetaSeq x a m / parisiThetaSeq x a' m'))
          (((1 * Θr - Θs * 1) / Θr ^ 2) / (Θs / Θr)) θ :=
        hdiv.log hratio_pos.ne'
      have hterm := (hlog.const_mul (-(2 * m 0)⁻¹)).add ih
      simp_rw [parisiThetaLogSum_succ]
      refine hterm.congr_deriv ?_
      have hΘs_eq : Θs = Θr - m 0 * a 0 ^ 2 := parisiThetaSeq_succ θ a m
      rw [parisiGibbsQuadSum_succ]
      change -(2 * m 0)⁻¹ * (((1 * Θr - Θs * 1) / Θr ^ 2) / (Θs / Θr)) +
          -(1 / 2 : ℝ) * parisiGibbsQuadSum θ a' m' =
        -(1 / 2 : ℝ) * (a 0 ^ 2 / (Θr * Θs) + parisiGibbsQuadSum θ a' m')
      have hm0 : m 0 ≠ 0 := hm 0
      field_simp [hm0, hΘr, hΘs]
      rw [hΘs_eq]; ring

/-- Exact radial derivative of `γ ↦ sflRdtSphQuad α d p c γ s` wherever
`ParisiThetaAdmissible (s * (2 * γ)) (sflRdtInnerB p) (sflRdtInnerExp c)` holds. -/
theorem hasDerivAt_sflRdtSphQuad (α : ℝ) {d : ℕ} {p c : Fin (d + 2) → ℝ}
    (hc : IsSflRdtCParams d c) {γSq s : ℝ}
    (hadm : ParisiThetaAdmissible (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c)) :
    HasDerivAt (fun γ ↦ sflRdtSphQuad α d p c γ s)
      (s * (1 - α * (parisiGibbsQuadSum (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c) +
        p (Fin.castSucc (Fin.last d)) /
          parisiThetaSeq (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c) ^ 2))) γSq := by
  let a := sflRdtInnerB p
  let m := sflRdtInnerExp c
  have hm : ∀ i : Fin d, m i ≠ 0 := fun i ↦ (hc.2.2 (Fin.rev i)).ne'
  have hθ : HasDerivAt (fun γ : ℝ ↦ s * (2 * γ)) (s * 2) γSq := by
    simpa only [zero_mul, zero_add, mul_one] using
      (hasDerivAt_const γSq s).fun_mul ((hasDerivAt_const γSq (2 : ℝ)).fun_mul (hasDerivAt_id' γSq))
  have hlog : HasDerivAt (fun γ ↦ parisiThetaLogSum (s * (2 * γ)) a m)
      ((-(1 / 2 : ℝ) * parisiGibbsQuadSum (s * (2 * γSq)) a m) * (s * 2)) γSq := by
    simpa only [Function.comp_def] using
      (hasDerivAt_parisiThetaLogSum (s * (2 * γSq)) a m hm hadm).comp γSq hθ
  have hΘ_ne : parisiThetaSeq (s * (2 * γSq)) a m ≠ 0 :=
    parisiThetaSeq_ne_zero_of_admissible hadm
  have hden : HasDerivAt (fun γ ↦ 2 * parisiThetaSeq (s * (2 * γ)) a m)
      (2 * (1 * (s * 2))) γSq := by
    simpa only [zero_mul, zero_add, Function.comp_def] using
      (hasDerivAt_const γSq (2 : ℝ)).fun_mul
        ((hasDerivAt_parisiThetaSeq_fst (s * (2 * γSq)) a m).comp γSq hθ)
  have hinv : HasDerivAt
      (fun γ ↦ p (Fin.castSucc (Fin.last d)) / (2 * parisiThetaSeq (s * (2 * γ)) a m))
      ((0 * (2 * parisiThetaSeq (s * (2 * γSq)) a m) -
        p (Fin.castSucc (Fin.last d)) * (2 * (1 * (s * 2)))) /
        (2 * parisiThetaSeq (s * (2 * γSq)) a m) ^ 2) γSq :=
    (hasDerivAt_const γSq _).fun_div hden (mul_ne_zero two_ne_zero hΘ_ne)
  have hlin : HasDerivAt (fun γ : ℝ ↦ s * γ) s γSq := by
    simpa only [zero_mul, zero_add, mul_one] using
      (hasDerivAt_const γSq s).fun_mul (hasDerivAt_id' γSq)
  simp_rw [sflRdtSphQuad_apply]
  refine (hlin.fun_add ((hasDerivAt_const γSq α).fun_mul (hlog.fun_add hinv))).congr_deriv ?_
  dsimp only [a, m]
  field_simp [hΘ_ne]; ring

/-- For `s = -1`, `0 ≤ α`, `0 ≤ p (Fin.castSucc (Fin.last d))`, and `∀ k, 0 < c_{k+1}`, the
radial derivative of `sflRdtSphQuad α d p c · (-1)` is antitone on `(0, ∞)`. -/
theorem antitoneOn_sflRdtSphQuad_deriv_neg {α : ℝ} (hα : 0 ≤ α) {d : ℕ}
    {p c : Fin (d + 2) → ℝ} (hp_last : 0 ≤ p (Fin.castSucc (Fin.last d)))
    (hc : IsSflRdtCParams d c) :
    AntitoneOn (fun γ ↦ -1 * (1 - α * (parisiGibbsQuadSum (-1 * (2 * γ))
        (sflRdtInnerB p) (sflRdtInnerExp c) +
      p (Fin.castSucc (Fin.last d)) /
        parisiThetaSeq (-1 * (2 * γ)) (sflRdtInnerB p) (sflRdtInnerExp c) ^ 2))) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  have hθ₁ : -1 * (2 * γ₁) < 0 := by linarith [mem_Ioi.mp hγ₁]
  have hθ_le : -1 * (2 * γ₂) ≤ -1 * (2 * γ₁) := by linarith
  have hm_nn : ∀ i : Fin d, 0 ≤ sflRdtInnerExp c i := fun i ↦ (hc.2.2 (Fin.rev i)).le
  have hquad := parisiGibbsQuadSum_antitone_neg (sflRdtInnerB p) (sflRdtInnerExp c)
    hθ_le hθ₁ hm_nn
  have hΘ₁_neg : parisiThetaSeq (-1 * (2 * γ₁)) (sflRdtInnerB p) (sflRdtInnerExp c) < 0 :=
    lt_of_le_of_lt (parisiThetaSeq_neg_of_neg _ _ hθ₁ hm_nn).2 hθ₁
  have hΘ_le : parisiThetaSeq (-1 * (2 * γ₂)) (sflRdtInnerB p) (sflRdtInnerExp c) ≤
      parisiThetaSeq (-1 * (2 * γ₁)) (sflRdtInnerB p) (sflRdtInnerExp c) := by
    simp_rw [parisiThetaSeq_eq_sub_sum]; linarith
  have hsq_le : parisiThetaSeq (-1 * (2 * γ₁)) (sflRdtInnerB p) (sflRdtInnerExp c) ^ 2 ≤
      parisiThetaSeq (-1 * (2 * γ₂)) (sflRdtInnerB p) (sflRdtInnerExp c) ^ 2 := by nlinarith
  have hdiv_le := div_le_div_of_nonneg_left hp_last (sq_pos_of_ne_zero hΘ₁_neg.ne) hsq_le
  nlinarith

/-- Global maximality on `(0, ∞)` of a `(-1)`-branch stationary point `γSq > 0` for
`sflRdtSphQuad α d p c · (-1)`. -/
theorem sflRdtSphQuad_le_max_of_hasDerivAt_neg {α : ℝ} (hα : 0 ≤ α) {d : ℕ}
    {p c : Fin (d + 2) → ℝ} (hp_last : 0 ≤ p (Fin.castSucc (Fin.last d)))
    (hc : IsSflRdtCParams d c) {γSq : ℝ} (hγSq : 0 < γSq)
    (hderiv : HasDerivAt (fun γ ↦ sflRdtSphQuad α d p c γ (-1)) 0 γSq)
    {γ : ℝ} (hγ : 0 < γ) :
    sflRdtSphQuad α d p c γ (-1) ≤ sflRdtSphQuad α d p c γSq (-1) := by
  let D : ℝ → ℝ := fun x ↦ -1 * (1 - α * (parisiGibbsQuadSum (-1 * (2 * x))
    (sflRdtInnerB p) (sflRdtInnerExp c) + p (Fin.castSucc (Fin.last d)) /
      parisiThetaSeq (-1 * (2 * x)) (sflRdtInnerB p) (sflRdtInnerExp c) ^ 2))
  have hder_all (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t ↦ sflRdtSphQuad α d p c t (-1)) (D x) x :=
    hasDerivAt_sflRdtSphQuad α hc
      (parisiThetaSeq_neg_of_neg _ _ (by linarith) fun i ↦ (hc.2.2 (Fin.rev i)).le).1
  have hD0 : D γSq = 0 := (hder_all γSq hγSq).unique hderiv
  have hanti := antitoneOn_sflRdtSphQuad_deriv_neg hα hp_last hc
  rcases lt_trichotomy γ γSq with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ D hlt
      (fun x hx ↦ (hder_all x (lt_of_lt_of_le hγ hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hder_all x (lt_trans hγ hx.1))
    have hq_nn : 0 ≤ (sflRdtSphQuad α d p c γSq (-1) - sflRdtSphQuad α d p c γ (-1)) /
        (γSq - γ) := by rw [← hslope, ← hD0]; exact hanti (lt_trans hγ hξ.1) hγSq hξ.2.le
    nlinarith [mul_nonneg hq_nn (sub_pos.mpr hlt).le,
      mul_div_cancel₀ (sflRdtSphQuad α d p c γSq (-1) - sflRdtSphQuad α d p c γ (-1))
        (sub_pos.mpr hlt).ne']
  · exact le_rfl
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ D hgt
      (fun x hx ↦ (hder_all x (lt_of_lt_of_le hγSq hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hder_all x (lt_trans hγSq hx.1))
    have hq_np : (sflRdtSphQuad α d p c γ (-1) - sflRdtSphQuad α d p c γSq (-1)) /
        (γ - γSq) ≤ 0 := by rw [← hslope, ← hD0]; exact hanti hγSq (lt_trans hγSq hξ.1) hξ.1.le
    have hmul := mul_nonpos_of_nonpos_of_nonneg hq_np (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith

end QuadDerivative

/-! ### 2. Asymptotic convergence `sflRdtSphPhi → sflRdtSphQuad` for arbitrary `d` -/

section SaddleConvergence

private lemma integrable_eval_sq_gaussianReal {m : ℕ} (i : Fin m) :
    Integrable (fun u : Fin m → ℝ ↦ u i ^ 2) (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  have h1 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
  exact ((measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i).integrable_comp
    h1.aestronglyMeasurable).mpr h1

private lemma integral_eval_sq_gaussianReal {m : ℕ} (i : Fin m) :
    ∫ u : Fin m → ℝ, u i ^ 2 ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) = 1 := by
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
  calc ∫ u : Fin m → ℝ, u i ^ 2 ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      = ∫ z : ℝ, z ^ 2 ∂Measure.map (Function.eval i)
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
        (integral_map hmp.measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
    _ = ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 := by rw [hmp.map_eq]
    _ = 1 := by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

private lemma integrable_quad_out_term {d m : ℕ} (θ₀ a_out : ℝ) (a mexp : Fin d → ℝ)
    (i : Fin m) :
    Integrable (fun u_out : Fin m → ℝ ↦
      parisiThetaLogSum θ₀ a mexp + (a_out * u_out i) ^ 2 / (2 * parisiThetaSeq θ₀ a mexp))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  rw [show (fun u_out : Fin m → ℝ ↦ parisiThetaLogSum θ₀ a mexp +
      (a_out * u_out i) ^ 2 / (2 * parisiThetaSeq θ₀ a mexp)) = fun u_out ↦
    parisiThetaLogSum θ₀ a mexp + (a_out ^ 2 / (2 * parisiThetaSeq θ₀ a mexp)) * u_out i ^ 2 from
      funext fun _ ↦ by ring]
  exact (integrable_const _).add ((integrable_eval_sq_gaussianReal i).const_mul _)

private lemma sflRdtSphQuad_eq_phi_sq {d m n : ℕ} (hn : 0 < n)
    {p q c : Fin (d + 2) → ℝ} (h : IsSflRdtParams d p q c)
    {γSq s : ℝ} (hs : s = 1 ∨ s = -1) (hγ : γSq ≠ 0)
    (hadm : ParisiThetaAdmissible (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c)) :
    sflRdtSphQuad ((m : ℝ) / n) d p c γSq s =
      (n : ℝ)⁻¹ * sflRdtPhi d m n c (fun u ↦
        s * (‖sflRdtUVec p (fun k ↦ (u k).1)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μm := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let θ₀ := s * (2 * γSq)
  rw [sflRdtPhi_fst_eq h (fun w ↦ s * (‖sflRdtUVec p w‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ)))]
  simp_rw [fun u_out ↦ (sflRdtQuad_cascade_eval (n := n) h hs hγ hadm u_out).2]
  have hint (i : Fin m) :=
    integrable_quad_out_term θ₀ (sflRdtB p (Fin.last d)) (sflRdtInnerB p) (sflRdtInnerExp c) i
  rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun i _ ↦ hint i),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun i _ ↦ hint i]
  have hterm_int (i : Fin m) : ∫ u_out : Fin m → ℝ,
      (parisiThetaLogSum θ₀ (sflRdtInnerB p) (sflRdtInnerExp c) +
        (sflRdtB p (Fin.last d) * u_out i) ^ 2 /
          (2 * parisiThetaSeq θ₀ (sflRdtInnerB p) (sflRdtInnerExp c))) ∂μm =
      parisiThetaLogSum θ₀ (sflRdtInnerB p) (sflRdtInnerExp c) +
        sflRdtB p (Fin.last d) ^ 2 /
          (2 * parisiThetaSeq θ₀ (sflRdtInnerB p) (sflRdtInnerExp c)) := by
    rw [show (fun u_out : Fin m → ℝ ↦
        parisiThetaLogSum θ₀ (sflRdtInnerB p) (sflRdtInnerExp c) +
          (sflRdtB p (Fin.last d) * u_out i) ^ 2 /
            (2 * parisiThetaSeq θ₀ (sflRdtInnerB p) (sflRdtInnerExp c))) =
        fun u_out ↦ parisiThetaLogSum θ₀ (sflRdtInnerB p) (sflRdtInnerExp c) +
          (sflRdtB p (Fin.last d) ^ 2 /
            (2 * parisiThetaSeq θ₀ (sflRdtInnerB p) (sflRdtInnerExp c))) * u_out i ^ 2
      from funext fun _ ↦ by ring,
      integral_add (integrable_const _) ((integrable_eval_sq_gaussianReal i).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_eval_sq_gaussianReal i, mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm_int i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    sflRdtB_sq h (Fin.last d), Fin.succ_last, h.2.1, sub_zero, sflRdtSphQuad_apply]
  dsimp only [θ₀]; field_simp [hn_pos.ne']

private lemma sflRdtUVec_norm_le_quad {d m n : ℕ} (p : Fin (d + 2) → ℝ)
    {γSq : ℝ} (hγ : 0 < γSq) (u_out : Fin m → ℝ) (v : Fin d → Fin m → ℝ) :
    √(n : ℝ) * ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)‖ ≤
      ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ) := by
  have hsn : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [← sub_nonneg, show ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
      (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ) -
      √(n : ℝ) * ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
      (fun j ↦ v (Fin.rev j)) u_out)‖ =
    (‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
      (fun j ↦ v (Fin.rev j)) u_out)‖ - 2 * γSq * √(n : ℝ)) ^ 2 / (4 * γSq) by
    field_simp [(mul_pos (by norm_num : (0 : ℝ) < 4) hγ).ne']; nlinarith [hsn]]
  positivity

private lemma measurable_sflRdtUVec_norm_slice {d m : ℕ} (p : Fin (d + 2) → ℝ)
    (a : ℝ) (u_out : Fin m → ℝ) :
    Measurable (fun v : Fin d → Fin m → ℝ ↦ a * ‖sflRdtUVec p (Fin.snoc
      (α := fun _ ↦ Fin m → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖) := by
  refine (continuous_const.mul (continuous_norm.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)))).measurable
  rw [show (fun v : Fin d → Fin m → ℝ ↦ ∑ k, sflRdtB p k *
      Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i) =
    fun v ↦ sflRdtB p (Fin.last d) * u_out i + ∑ l : Fin d, sflRdtInnerB p l * v l i from
      funext fun v ↦ sflRdtUVec_coord_eq p v u_out i]
  exact continuous_const.add (continuous_finsetSum _ fun l _ ↦
    continuous_const.mul ((continuous_apply i).comp (continuous_apply l)))

private lemma measurable_parisiCascadeSeq_uVec_norm {d m : ℕ} (p c : Fin (d + 2) → ℝ) (a : ℝ) :
    Measurable (fun u_out : Fin m → ℝ ↦
      parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (sflRdtInnerExp c) (fun v ↦ a * ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
          (fun j ↦ v (Fin.rev j)) u_out)‖)) := by
  refine measurable_parisiCascadeSeq _ _ (F := fun q : (Fin m → ℝ) × (Fin d → Fin m → ℝ) ↦
    a * ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ q.2 (Fin.rev j)) q.1)‖) ?_
  refine (continuous_const.mul (continuous_norm.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)))).measurable
  rw [show (fun q : (Fin m → ℝ) × (Fin d → Fin m → ℝ) ↦ ∑ k, sflRdtB p k *
      Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun j ↦ q.2 (Fin.rev j)) q.1 k i) =
    fun q ↦ sflRdtB p (Fin.last d) * q.1 i + ∑ l : Fin d, sflRdtInnerB p l * q.2 l i from
      funext fun q ↦ sflRdtUVec_coord_eq p q.2 q.1 i]
  exact (continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
    (continuous_finsetSum _ fun l _ ↦ continuous_const.mul
      ((continuous_apply i).comp ((continuous_apply l).comp continuous_snd)))

private lemma integrable_parisiCascadeSeq_quad_out {d m n : ℕ}
    {p q c : Fin (d + 2) → ℝ} (h : IsSflRdtParams d p q c)
    {γSq s : ℝ} (hs : s = 1 ∨ s = -1) (hγ : γSq ≠ 0)
    (hadm : ParisiThetaAdmissible (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c)) :
    Integrable (fun u_out : Fin m → ℝ ↦ parisiCascadeSeq
      (fun _ : Fin d ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (sflRdtInnerExp c)
      (fun v ↦ s * (‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  simp_rw [fun u_out ↦ (sflRdtQuad_cascade_eval (n := n) h hs hγ hadm u_out).2]
  exact (integrable_const _).add
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_quad_out_term _ _ _ _ i)

private def qConst (d : ℕ) : Fin (d + 2) → ℝ :=
  fun i ↦ if i = Fin.last (d + 1) then 0 else 1

private lemma isSflRdtParams_of_p_c {d : ℕ} {p c : Fin (d + 2) → ℝ}
    (hp : p 0 = 1 ∧ p (Fin.last (d + 1)) = 0 ∧ Antitone p) (hc : IsSflRdtCParams d c) :
    IsSflRdtParams d p (qConst d) c := by
  refine ⟨hp.1, hp.2.1, hp.2.2, ?_, ?_, ?_, hc.1, hc.2.1, hc.2.2⟩
  · simp [qConst, show (0 : Fin (d + 2)) ≠ Fin.last (d + 1) from Fin.ext_iff.ne.mpr (by simp)]
  · simp [qConst]
  · intro i j hij
    by_cases hi : i = Fin.last (d + 1) <;> by_cases hj : j = Fin.last (d + 1)
    · simp [qConst, hi, hj]
    · exact absurd (le_antisymm (Fin.le_last j) (hi ▸ hij)) hj
    · simp [qConst, hi, hj]
    · simp [qConst, hi, hj]

private lemma tendsto_sflRdtInnerB_of_tendsto {d : ℕ} {p_n : ℕ → Fin (d + 2) → ℝ}
    {pHat : Fin (d + 2) → ℝ} (hp : Tendsto p_n atTop (𝓝 pHat)) :
    (∀ i : Fin d, Tendsto (fun n ↦ sflRdtInnerB (p_n n) i) atTop (𝓝 (sflRdtInnerB pHat i))) ∧
      Tendsto (fun n ↦ sflRdtB (p_n n) (Fin.last d)) atTop (𝓝 (sflRdtB pHat (Fin.last d))) := by
  have hp_i := tendsto_pi_nhds.mp hp
  refine ⟨fun i ↦ Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hp_i _).sub (hp_i _)), Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hp_i _).sub (hp_i _))⟩

private lemma tendsto_sflRdtInnerExp_of_tendsto {d : ℕ} {c_n : ℕ → Fin (d + 2) → ℝ}
    {cHat : Fin (d + 2) → ℝ} (hc : Tendsto c_n atTop (𝓝 cHat)) (i : Fin d) :
    Tendsto (fun n ↦ sflRdtInnerExp (c_n n) i) atTop (𝓝 (sflRdtInnerExp cHat i)) :=
  (tendsto_pi_nhds.mp hc) _

private lemma tendsto_finset_sum_eval {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) :=
  tendsto_finsetSum s hf

private lemma measurable_finset_sum_eval {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ ∑ i ∈ s, f i x) :=
  Finset.measurable_sum s hf

private lemma tendsto_parisiThetaSeq_eval :
    ∀ {r : ℕ} {θ_n : ℕ → ℝ} {θHat : ℝ} {a_n m_n : ℕ → Fin r → ℝ} {aHat mHat : Fin r → ℝ},
      Tendsto θ_n atTop (𝓝 θHat) →
      (∀ i, Tendsto (fun n ↦ a_n n i) atTop (𝓝 (aHat i))) →
      (∀ i, Tendsto (fun n ↦ m_n n i) atTop (𝓝 (mHat i))) →
      Tendsto (fun n ↦ parisiThetaSeq (θ_n n) (a_n n) (m_n n)) atTop
        (𝓝 (parisiThetaSeq θHat aHat mHat)) := by
  intro r θ_n θHat a_n m_n aHat mHat hθ ha hm
  simp_rw [parisiThetaSeq_eq_sub_sum]
  exact hθ.sub (tendsto_finsetSum Finset.univ fun i _ ↦ (hm i).mul ((ha i).pow 2))

private lemma eventually_parisiThetaAdmissible_of_tendsto :
    ∀ {r : ℕ} {θ_n : ℕ → ℝ} {θHat : ℝ} {a_n m_n : ℕ → Fin r → ℝ} {aHat mHat : Fin r → ℝ},
      Tendsto θ_n atTop (𝓝 θHat) →
      (∀ i, Tendsto (fun n ↦ a_n n i) atTop (𝓝 (aHat i))) →
      (∀ i, Tendsto (fun n ↦ m_n n i) atTop (𝓝 (mHat i))) →
      ParisiThetaAdmissible θHat aHat mHat →
      ∀ᶠ n in atTop, ParisiThetaAdmissible (θ_n n) (a_n n) (m_n n)
  | 0, _, _, _, _, _, _, hθ, _, _, hadm => by
      simp_rw [parisiThetaAdmissible_zero]
      exact hθ.eventually_ne hadm
  | r + 1, _, θHat, _, _, aHat, mHat, hθ, ha, hm, hadm => by
      have ih := eventually_parisiThetaAdmissible_of_tendsto hθ
        (fun i : Fin r ↦ ha i.succ) (fun i : Fin r ↦ hm i.succ) hadm.1
      have hΘr_lim := tendsto_parisiThetaSeq_eval hθ
        (fun i : Fin r ↦ ha i.succ) (fun i : Fin r ↦ hm i.succ)
      have hΘs_lim := tendsto_parisiThetaSeq_eval hθ ha hm
      have hΘr_ne : parisiThetaSeq θHat (fun i : Fin r ↦ aHat i.succ)
          (fun i : Fin r ↦ mHat i.succ) ≠ 0 :=
        parisiThetaSeq_ne_zero_of_admissible hadm.1
      have hratio_ev := (hΘs_lim.div hΘr_lim hΘr_ne).eventually (eventually_gt_nhds hadm.2)
      filter_upwards [ih, hratio_ev] with n hn hr
      rw [parisiThetaAdmissible_succ]; exact ⟨hn, hr⟩

private lemma tendsto_parisiThetaLogSum_eval :
    ∀ {r : ℕ} {θ_n : ℕ → ℝ} {θHat : ℝ} {a_n m_n : ℕ → Fin r → ℝ} {aHat mHat : Fin r → ℝ},
      Tendsto θ_n atTop (𝓝 θHat) →
      (∀ i, Tendsto (fun n ↦ a_n n i) atTop (𝓝 (aHat i))) →
      (∀ i, Tendsto (fun n ↦ m_n n i) atTop (𝓝 (mHat i))) →
      (∀ i, mHat i ≠ 0) → ParisiThetaAdmissible θHat aHat mHat →
      Tendsto (fun n ↦ parisiThetaLogSum (θ_n n) (a_n n) (m_n n)) atTop
        (𝓝 (parisiThetaLogSum θHat aHat mHat))
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [parisiThetaLogSum_zero]; exact tendsto_const_nhds
  | r + 1, _, _, _, _, _, _, hθ, ha, hm, hmne, hadm => by
      have ih := tendsto_parisiThetaLogSum_eval hθ (fun i : Fin r ↦ ha i.succ)
        (fun i : Fin r ↦ hm i.succ) (fun i : Fin r ↦ hmne i.succ) hadm.1
      have hΘr_lim := tendsto_parisiThetaSeq_eval hθ
        (fun i : Fin r ↦ ha i.succ) (fun i : Fin r ↦ hm i.succ)
      have hΘs_lim := tendsto_parisiThetaSeq_eval hθ ha hm
      have hΘr_ne := parisiThetaSeq_ne_zero_of_admissible hadm.1
      have hlog := (Real.continuousAt_log hadm.2.ne').tendsto.comp (hΘs_lim.div hΘr_lim hΘr_ne)
      have hc_lim := (((tendsto_const_nhds (x := (2 : ℝ))).mul (hm 0)).inv₀
        (mul_ne_zero two_ne_zero (hmne 0))).neg
      simp_rw [parisiThetaLogSum_succ]
      exact (hc_lim.mul hlog).add ih

private lemma tendsto_sflRdtSphQuad_of_tendsto {d : ℕ} {α_n : ℕ → ℝ} {α : ℝ}
    (hα : Tendsto α_n atTop (𝓝 α)) {p_n c_n : ℕ → Fin (d + 2) → ℝ}
    {pHat cHat : Fin (d + 2) → ℝ} (hp : Tendsto p_n atTop (𝓝 pHat))
    (hc : Tendsto c_n atTop (𝓝 cHat)) (hcHat : IsSflRdtCParams d cHat)
    {γ s : ℝ} (hadm : ParisiThetaAdmissible (s * (2 * γ))
      (sflRdtInnerB pHat) (sflRdtInnerExp cHat)) :
    Tendsto (fun n ↦ sflRdtSphQuad (α_n n) d (p_n n) (c_n n) γ s) atTop
      (𝓝 (sflRdtSphQuad α d pHat cHat γ s)) := by
  have hB := (tendsto_sflRdtInnerB_of_tendsto hp).1
  have hE := tendsto_sflRdtInnerExp_of_tendsto hc
  have hmne : ∀ i : Fin d, sflRdtInnerExp cHat i ≠ 0 := fun i ↦ (hcHat.2.2 (Fin.rev i)).ne'
  have hls := tendsto_parisiThetaLogSum_eval (θ_n := fun _ ↦ s * (2 * γ)) tendsto_const_nhds
    hB hE hmne hadm
  have hΘ := tendsto_parisiThetaSeq_eval (θ_n := fun _ ↦ s * (2 * γ)) tendsto_const_nhds hB hE
  have hΘ_ne := parisiThetaSeq_ne_zero_of_admissible hadm
  have hlast := (tendsto_pi_nhds.mp hp) (Fin.castSucc (Fin.last d))
  have hfrac := hlast.div (tendsto_const_nhds.mul hΘ) (mul_ne_zero two_ne_zero hΘ_ne)
  exact tendsto_const_nhds.add (hα.mul (hls.add hfrac))

private lemma parisiGibbsIntegral_finset_sum {k : ℕ} {Ω : Fin k → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (m : Fin k → ℝ) (G : (∀ i, Ω i) → ℝ) (hG : ParisiCascadeIntegrable μ m G)
    {ι : Type*} (s : Finset ι) (H : ι → (∀ i, Ω i) → ℝ)
    (hH : ∀ j ∈ s, ParisiGibbsIntegrable μ m G (H j)) :
    ParisiGibbsIntegrable μ m G (fun v ↦ ∑ j ∈ s, H j v) ∧
      parisiGibbsIntegral μ m G (fun v ↦ ∑ j ∈ s, H j v) =
        ∑ j ∈ s, parisiGibbsIntegral μ m G (H j) := by
  induction s using Finset.cons_induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact parisiGibbsIntegral_const_H μ m hG 0
  | cons a s ha ih =>
      have ha_int := hH a (Finset.mem_cons_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih (fun j hj ↦ hH j (Finset.mem_cons_of_mem hj))
      have hadd := parisiGibbsIntegral_add_H μ m ha_int hs_int
      refine ⟨?_, ?_⟩
      · simpa only [Finset.sum_cons ha] using hadd.1
      · simpa only [Finset.sum_cons ha, hs_eq] using hadd.2

private lemma integrable_eval_pow_four_gaussianReal {m : ℕ} (i : Fin m) :
    Integrable (fun u : Fin m → ℝ ↦ u i ^ 4) (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  have hm4 := memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (ENNReal.ofNat_ne_top)
  have h4 : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) :=
    (hm4.integrable_norm_pow (by simp)).mono'
      (continuous_pow 4).aestronglyMeasurable (ae_of_all _ fun w ↦ by simp)
  exact ((measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i).integrable_comp
    h4.aestronglyMeasurable).mpr h4

private lemma integral_eval_pow_four_gaussianReal {m : ℕ} (i : Fin m) :
    ∫ u : Fin m → ℝ, u i ^ 4 ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) = 3 := by
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
  calc ∫ u : Fin m → ℝ, u i ^ 4 ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      = ∫ z : ℝ, z ^ 4 ∂Measure.map (Function.eval i)
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
        (integral_map hmp.measurable.aemeasurable (continuous_pow 4).aestronglyMeasurable).symm
    _ = ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 := by rw [hmp.map_eq]
    _ = 3 := by simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

private lemma integral_prod_eval_two {m : ℕ} {i j : Fin m} (hij : i ≠ j) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun u : Fin m → ℝ ↦ f (u i) * f (u j))
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ∧
      ∫ u : Fin m → ℝ, f (u i) * f (u j) ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
        (∫ z : ℝ, f z ∂gaussianReal 0 1) ^ 2 := by
  let g : Fin m → ℝ → ℝ := fun a z ↦ if a = i then f z else if a = j then f z else 1
  have hg (a : Fin m) : Integrable (g a) (gaussianReal 0 1) := by
    by_cases ha : a = i
    · subst ha; simpa only [g, ↓reduceIte] using hf
    · by_cases hb : a = j
      · subst hb; simpa only [g, ha, ite_false, ↓reduceIte] using hf
      · simpa only [g, ha, hb, ite_false] using integrable_const (1 : ℝ)
  have hfn : (fun u : Fin m → ℝ ↦ ∏ a : Fin m, g a (u a)) = fun u ↦ f (u i) * f (u j) := by
    ext u
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.prod_eq_one fun a ha ↦ by
        simp [g, (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1, (Finset.mem_erase.mp ha).1],
      mul_one]
    simp [g, hij.symm]
  refine ⟨hfn ▸ Integrable.fintype_prod hg, ?_⟩
  rw [← hfn, integral_fintype_prod_eq_prod g,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.prod_eq_one fun a ha ↦ by
      simp [g, (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1, (Finset.mem_erase.mp ha).1],
    mul_one]
  simp [g, hij.symm, sq]

private lemma gibbs_uVec_sq_sub_mean_le {d m n : ℕ} {γSq : ℝ} (hγ : 0 < γSq)
    {p c : Fin (d + 2) → ℝ} (hc : IsSflRdtCParams d c)
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) :
    let θ₀ := 2 * γSq
    let a := sflRdtInnerB p
    let mexp := sflRdtInnerExp c
    let a_out := sflRdtB p (Fin.last d)
    let Θd := parisiThetaSeq θ₀ a mexp
    let M₁ := (θ₀ / Θd) ^ 2 * a_out ^ 2 + θ₀ ^ 2 * parisiGibbsQuadSum θ₀ a mexp
    let C4 := parisiGibbsFourCoeffs θ₀ a mexp
    let M₂ := 3 * C4.1 * a_out ^ 4 + C4.2.1 * a_out ^ 2 + C4.2.2
    let c₀ := 4 * γSq ^ 2 * (n : ℝ)
    let μm := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
    let μd := fun _ : Fin d ↦ μm
    let G : (Fin m → ℝ) → (Fin d → Fin m → ℝ) → ℝ := fun u_out v ↦
      ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ)
    let Xnorm : (Fin m → ℝ) → (Fin d → Fin m → ℝ) → ℝ := fun u_out v ↦
      (‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 - c₀) ^ 2
    (∀ u_out, ParisiGibbsIntegrable μd mexp (G u_out) (Xnorm u_out)) ∧
      Integrable (fun u_out ↦ parisiGibbsIntegral μd mexp (G u_out) (Xnorm u_out)) μm ∧
      ∫ u_out, parisiGibbsIntegral μd mexp (G u_out) (Xnorm u_out) ∂μm ≤
        (m : ℝ) * M₂ + ((m : ℝ) * M₁ - c₀) ^ 2 := by
  intro θ₀ a mexp a_out Θd M₁ C4 M₂ c₀ μm μd G Xnorm
  have hm_ne : ∀ l : Fin d, mexp l ≠ 0 := fun l ↦ (hc.2.2 (Fin.rev l)).ne'
  have hθ₀_sq : (1 : ℝ) / (4 * γSq) = 1 / (2 * θ₀) := by dsimp only [θ₀]; field_simp [hγ.ne']; ring
  let g₀ : ℝ → (Fin d → ℝ) → ℝ := fun z₀ w ↦ (a_out * z₀ + ∑ l : Fin d, a l * w l) ^ 2 / (2 * θ₀)
  let X₀ : ℝ → (Fin d → ℝ) → ℝ := fun z₀ w ↦ (a_out * z₀ + ∑ l : Fin d, a l * w l) ^ 2
  let g : Fin m → ℝ → (Fin d → ℝ) → ℝ := fun _ ↦ g₀
  let X : Fin m → ℝ → (Fin d → ℝ) → ℝ := fun _ ↦ X₀
  have hg_casc (u_out : Fin m → ℝ) (i : Fin m) :
      ParisiCascadeIntegrable (fun _ : Fin d ↦ gaussianReal 0 1) mexp (g i (u_out i)) :=
    parisiCascadeIntegrable_sq_div_two θ₀ (a_out * u_out i) a mexp hm_ne hadm
  have hg_sum_casc (u_out : Fin m → ℝ) :
      ParisiCascadeIntegrable μd mexp (fun v ↦ ∑ i : Fin m, g i (u_out i) (fun l ↦ v l i)) :=
    parisiCascadeIntegrable_pi_sum _ mexp hm_ne (fun i ↦ g i (u_out i)) (hg_casc u_out)
  have hnorm_eq (u_out : Fin m → ℝ) (v : Fin d → Fin m → ℝ) :
      ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin m → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 = ∑ i : Fin m, X i (u_out i) (fun l ↦ v l i) := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sflRdtUVec_coord_eq]
  have hG_eq (u_out : Fin m → ℝ) :
      G u_out = fun v ↦ (∑ i : Fin m, g i (u_out i) (fun l ↦ v l i)) + γSq * (n : ℝ) := by
    ext v; dsimp only [G, g, g₀, X, X₀]; rw [hnorm_eq, Finset.sum_div]
    refine congrArg (· + γSq * n) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have : X₀ (u_out i) (fun l ↦ v l i) / (4 * γSq) =
        X₀ (u_out i) (fun l ↦ v l i) * (1 / (4 * γSq)) := by ring
    rw [this, hθ₀_sq]; ring
  let μ₁ : ℝ → ℝ := fun z ↦ (θ₀ / Θd) ^ 2 * (a_out * z) ^ 2 + θ₀ ^ 2 * parisiGibbsQuadSum θ₀ a mexp
  let ν₂ : ℝ → ℝ := fun z ↦ C4.1 * (a_out * z) ^ 4 + C4.2.1 * (a_out * z) ^ 2 + C4.2.2
  have h1d_sq (z : ℝ) :
      ParisiGibbsIntegrable (fun _ : Fin d ↦ gaussianReal 0 1) mexp (g₀ z) (X₀ z) ∧
        parisiGibbsIntegral (fun _ : Fin d ↦ gaussianReal 0 1) mexp (g₀ z) (X₀ z) = μ₁ z :=
    parisiGibbsIntegral_sq_eq θ₀ (a_out * z) a mexp hm_ne hadm
  have h1d_four (z : ℝ) :
      ParisiGibbsIntegrable (fun _ : Fin d ↦ gaussianReal 0 1) mexp (g₀ z)
          (fun w ↦ (X₀ z w) ^ 2) ∧
        parisiGibbsIntegral (fun _ : Fin d ↦ gaussianReal 0 1) mexp (g₀ z)
            (fun w ↦ (X₀ z w) ^ 2) = ν₂ z := by
    simpa only [X₀, ← pow_mul] using
      parisiGibbsIntegral_pow_four_eq θ₀ (a_out * z) a mexp hm_ne hadm
  have hcoord_sq (u_out : Fin m → ℝ) (i : Fin m) :
      ParisiGibbsIntegrable μd mexp (fun v ↦ ∑ k : Fin m, g k (u_out k) (fun l ↦ v l k))
          (fun v ↦ X i (u_out i) (fun l ↦ v l i)) ∧
        parisiGibbsIntegral μd mexp (fun v ↦ ∑ k : Fin m, g k (u_out k) (fun l ↦ v l k))
            (fun v ↦ X i (u_out i) (fun l ↦ v l i)) = μ₁ (u_out i) :=
    parisiGibbsIntegral_pi_coord _ mexp hm_ne (fun k ↦ g k (u_out k)) (hg_casc u_out) i
      (X i (u_out i)) (h1d_sq (u_out i)).1 |>.imp id (·.trans (h1d_sq (u_out i)).2)
  have hcoord_pair (u_out : Fin m → ℝ) (q : Fin m × Fin m) :
      ParisiGibbsIntegrable μd mexp (fun v ↦ ∑ k : Fin m, g k (u_out k) (fun l ↦ v l k))
          (fun v ↦ X q.1 (u_out q.1) (fun l ↦ v l q.1) *
            X q.2 (u_out q.2) (fun l ↦ v l q.2)) ∧
        parisiGibbsIntegral μd mexp (fun v ↦ ∑ k : Fin m, g k (u_out k) (fun l ↦ v l k))
            (fun v ↦ X q.1 (u_out q.1) (fun l ↦ v l q.1) *
              X q.2 (u_out q.2) (fun l ↦ v l q.2)) =
          if q.1 = q.2 then ν₂ (u_out q.1) else μ₁ (u_out q.1) * μ₁ (u_out q.2) := by
    by_cases hq : q.1 = q.2
    · simp only [hq, ↓reduceIte]
      have hsq_eq : (fun v : Fin d → Fin m → ℝ ↦ X q.2 (u_out q.2) (fun l ↦ v l q.2) *
            X q.2 (u_out q.2) (fun l ↦ v l q.2)) =
          fun v ↦ (X q.2 (u_out q.2) (fun l ↦ v l q.2)) ^ 2 := funext fun _ ↦ (sq _).symm
      rw [hsq_eq]
      exact parisiGibbsIntegral_pi_coord _ mexp hm_ne (fun k ↦ g k (u_out k)) (hg_casc u_out) q.2
        (fun w ↦ (X q.2 (u_out q.2) w) ^ 2) (h1d_four (u_out q.2)).1 |>.imp id
        (·.trans (h1d_four (u_out q.2)).2)
    · simp only [hq, ite_false]
      have htwo := parisiGibbsIntegral_pi_prod_two _ mexp hm_ne (fun k ↦ g k (u_out k))
        (hg_casc u_out) hq (X q.1 (u_out q.1)) (X q.2 (u_out q.2))
        (h1d_sq (u_out q.1)).1 (h1d_sq (u_out q.2)).1
      refine ⟨htwo.1, htwo.2.trans ?_⟩
      rw [(h1d_sq (u_out q.1)).2, (h1d_sq (u_out q.2)).2]
  have hXnorm_eval (u_out : Fin m → ℝ) :
      ParisiGibbsIntegrable μd mexp (G u_out) (Xnorm u_out) ∧
        parisiGibbsIntegral μd mexp (G u_out) (Xnorm u_out) =
          (∑ q : Fin m × Fin m,
            if q.1 = q.2 then ν₂ (u_out q.1) else μ₁ (u_out q.1) * μ₁ (u_out q.2)) +
          (-2 * c₀) * (∑ i : Fin m, μ₁ (u_out i)) + c₀ ^ 2 := by
    have hX_split : Xnorm u_out = fun v ↦
        ((∑ q : Fin m × Fin m, X q.1 (u_out q.1) (fun l ↦ v l q.1) *
            X q.2 (u_out q.2) (fun l ↦ v l q.2)) +
          (-2 * c₀) * (∑ i : Fin m, X i (u_out i) (fun l ↦ v l i))) + c₀ ^ 2 := by
      ext v; dsimp only [Xnorm]; rw [hnorm_eq]
      rw [sub_sq, sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']; ring
    have hsum1 := parisiGibbsIntegral_finset_sum μd mexp _ (hg_sum_casc u_out) Finset.univ
      (fun q : Fin m × Fin m ↦ fun v ↦ X q.1 (u_out q.1) (fun l ↦ v l q.1) *
        X q.2 (u_out q.2) (fun l ↦ v l q.2))
      (fun q _ ↦ (hcoord_pair u_out q).1)
    have hsum2 := parisiGibbsIntegral_finset_sum μd mexp _ (hg_sum_casc u_out) Finset.univ
      (fun i : Fin m ↦ fun v ↦ X i (u_out i) (fun l ↦ v l i))
      (fun i _ ↦ (hcoord_sq u_out i).1)
    have hlin2 := parisiGibbsIntegral_const_mul_H μd mexp (-2 * c₀) hsum2.1
    have hadd1 := parisiGibbsIntegral_add_H μd mexp hsum1.1 hlin2.1
    have hconst := parisiGibbsIntegral_const_H μd mexp (hg_sum_casc u_out) (c₀ ^ 2)
    have hadd2 := parisiGibbsIntegral_add_H μd mexp hadd1.1 hconst.1
    rw [hX_split, hG_eq]
    refine ⟨parisiGibbsIntegrable_add_const_G μd mexp hm_ne (hg_sum_casc u_out) _ hadd2.1, ?_⟩
    rw [parisiGibbsIntegral_add_const_G μd mexp hm_ne (hg_sum_casc u_out) _ _,
      hadd2.2, hadd1.2, hsum1.2, hlin2.2, hsum2.2, hconst.2]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun q _ ↦ (hcoord_pair u_out q).2
    · exact congrArg ((-2 * c₀) * ·) (Finset.sum_congr rfl fun i _ ↦ (hcoord_sq u_out i).2)
  have hμ₁_int_1d : Integrable μ₁ (gaussianReal 0 1) := by
    have hsq1 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
    rw [show μ₁ = fun z ↦
        ((θ₀ / Θd) ^ 2 * a_out ^ 2) * z ^ 2 + θ₀ ^ 2 * parisiGibbsQuadSum θ₀ a mexp
      from funext fun z ↦ by dsimp only [μ₁]; ring]
    exact (hsq1.const_mul _).add (integrable_const _)
  have hμ₁_mean_1d : ∫ z : ℝ, μ₁ z ∂gaussianReal 0 1 = M₁ := by
    have hsq1 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
    rw [show μ₁ = fun z ↦
        ((θ₀ / Θd) ^ 2 * a_out ^ 2) * z ^ 2 + θ₀ ^ 2 * parisiGibbsQuadSum θ₀ a mexp
      from funext fun z ↦ by dsimp only [μ₁]; ring,
      integral_add (hsq1.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul,
      show ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 from by
        simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1]
    dsimp only [M₁]; ring
  have hμ₁_int (i : Fin m) : Integrable (fun u_out : Fin m → ℝ ↦ μ₁ (u_out i)) μm ∧
      ∫ u_out : Fin m → ℝ, μ₁ (u_out i) ∂μm = M₁ := by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
    refine ⟨((hmp.integrable_comp hμ₁_int_1d.aestronglyMeasurable).mpr hμ₁_int_1d), ?_⟩
    calc ∫ u_out : Fin m → ℝ, μ₁ (u_out i) ∂μm
        = ∫ z : ℝ, μ₁ z ∂Measure.map (Function.eval i) μm :=
          (integral_map hmp.measurable.aemeasurable
            (hmp.map_eq.symm ▸ hμ₁_int_1d.aestronglyMeasurable)).symm
      _ = ∫ z : ℝ, μ₁ z ∂gaussianReal 0 1 := by rw [hmp.map_eq]
      _ = M₁ := hμ₁_mean_1d
  have hν₂_int (i : Fin m) : Integrable (fun u_out : Fin m → ℝ ↦ ν₂ (u_out i)) μm ∧
      ∫ u_out : Fin m → ℝ, ν₂ (u_out i) ∂μm = M₂ := by
    have hi4 := integrable_eval_pow_four_gaussianReal i
    have hi2 := integrable_eval_sq_gaussianReal i
    have hrew : (fun u_out : Fin m → ℝ ↦ ν₂ (u_out i)) =
        fun u_out ↦ (C4.1 * a_out ^ 4) * u_out i ^ 4 + (C4.2.1 * a_out ^ 2) * u_out i ^ 2 +
          C4.2.2 := funext fun u_out ↦ by dsimp only [ν₂]; ring
    rw [hrew]
    refine ⟨((hi4.const_mul _).add (hi2.const_mul _)).add (integrable_const _), ?_⟩
    rw [integral_add
        (f := fun u_out : Fin m → ℝ ↦
          (C4.1 * a_out ^ 4) * u_out i ^ 4 + (C4.2.1 * a_out ^ 2) * u_out i ^ 2)
        (g := fun _ ↦ C4.2.2) ((hi4.const_mul _).add (hi2.const_mul _)) (integrable_const _),
      integral_add (f := fun u_out : Fin m → ℝ ↦ (C4.1 * a_out ^ 4) * u_out i ^ 4)
        (g := fun u_out ↦ (C4.2.1 * a_out ^ 2) * u_out i ^ 2)
        (hi4.const_mul _) (hi2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_eval_pow_four_gaussianReal i, integral_eval_sq_gaussianReal i]
    dsimp only [M₂]; ring
  have hpair_int (q : Fin m × Fin m) :
      Integrable (fun u_out : Fin m → ℝ ↦
        if q.1 = q.2 then ν₂ (u_out q.1) else μ₁ (u_out q.1) * μ₁ (u_out q.2)) μm ∧
      ∫ u_out : Fin m → ℝ,
        (if q.1 = q.2 then ν₂ (u_out q.1) else μ₁ (u_out q.1) * μ₁ (u_out q.2)) ∂μm =
        if q.1 = q.2 then M₂ else M₁ * M₁ := by
    by_cases hq : q.1 = q.2
    · simpa only [hq, ↓reduceIte] using hν₂_int q.1
    · have hp := integral_prod_eval_two hq hμ₁_int_1d
      simpa only [hq, ite_false, hμ₁_mean_1d, sq] using hp
  have hrew_out : (fun u_out : Fin m → ℝ ↦ parisiGibbsIntegral μd mexp (G u_out) (Xnorm u_out)) =
      fun u_out ↦ (∑ q : Fin m × Fin m,
          if q.1 = q.2 then ν₂ (u_out q.1) else μ₁ (u_out q.1) * μ₁ (u_out q.2)) +
        (-2 * c₀) * (∑ i : Fin m, μ₁ (u_out i)) + c₀ ^ 2 :=
    funext fun u_out ↦ (hXnorm_eval u_out).2
  have hint_s1 : Integrable (fun u_out : Fin m → ℝ ↦ ∑ q : Fin m × Fin m,
      if q.1 = q.2 then ν₂ (u_out q.1) else μ₁ (u_out q.1) * μ₁ (u_out q.2)) μm :=
    integrable_finsetSum Finset.univ fun q _ ↦ (hpair_int q).1
  have hint_s2 : Integrable (fun u_out : Fin m → ℝ ↦ (-2 * c₀) * ∑ i : Fin m, μ₁ (u_out i)) μm :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hμ₁_int i).1).const_mul _
  refine ⟨fun u_out ↦ (hXnorm_eval u_out).1, ?_, ?_⟩
  · rw [hrew_out]; exact (hint_s1.add hint_s2).add (integrable_const _)
  · rw [hrew_out,
      integral_add (f := fun u_out : Fin m → ℝ ↦ (∑ q : Fin m × Fin m,
        if q.1 = q.2 then ν₂ (u_out q.1) else μ₁ (u_out q.1) * μ₁ (u_out q.2)) +
        (-2 * c₀) * (∑ i : Fin m, μ₁ (u_out i))) (g := fun _ ↦ c₀ ^ 2)
        (hint_s1.add hint_s2) (integrable_const _),
      integral_add (f := fun u_out : Fin m → ℝ ↦ ∑ q : Fin m × Fin m,
        if q.1 = q.2 then ν₂ (u_out q.1) else μ₁ (u_out q.1) * μ₁ (u_out q.2))
        (g := fun u_out ↦ (-2 * c₀) * (∑ i : Fin m, μ₁ (u_out i))) hint_s1 hint_s2,
      integral_finsetSum _ fun q _ ↦ (hpair_int q).1,
      integral_const_mul, integral_finsetSum _ fun i _ ↦ (hμ₁_int i).1,
      integral_const, probReal_univ, one_smul]
    simp_rw [fun q ↦ (hpair_int q).2, fun i ↦ (hμ₁_int i).2]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Fintype.sum_prod_type]
    have hsplit_i (i : Fin m) :
        (∑ j : Fin m, if i = j then M₂ else M₁ * M₁) =
          M₂ + ∑ j ∈ Finset.univ.erase i, M₁ * M₁ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, add_right_inj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1.symm]
    simp_rw [hsplit_i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm_pos]; norm_num
      simp_rw [hm_sub]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hmn_nn : 0 ≤ (m : ℝ) * M₁ ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg M₁)
      nlinarith [hmn_nn, show ((m : ℝ) * M₁ - c₀) ^ 2 =
        (m : ℝ) ^ 2 * M₁ ^ 2 - 2 * c₀ * (m : ℝ) * M₁ + c₀ ^ 2 by ring]

private lemma tendsto_sflRdtSphPhi_of_tendsto_pos {d : ℕ} {m : ℕ → ℕ} {α : ℝ}
    (_hα : 0 < α) (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α))
    {pHat cHat : Fin (d + 2) → ℝ}
    (hpHat : pHat 0 = 1 ∧ pHat (Fin.last (d + 1)) = 0 ∧ Antitone pHat)
    (hcHat : IsSflRdtCParams d cHat) {γSq : ℝ} (hγ : 0 < γSq)
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB pHat) (sflRdtInnerExp cHat))
    (hderiv : HasDerivAt (fun γ ↦ sflRdtSphQuad α d pHat cHat γ 1) 0 γSq)
    {p_n c_n : ℕ → Fin (d + 2) → ℝ}
    (hp_n : ∀ᶠ n in atTop, p_n n 0 = 1 ∧ p_n n (Fin.last (d + 1)) = 0 ∧ Antitone (p_n n))
    (hc_n : ∀ᶠ n in atTop, IsSflRdtCParams d (c_n n))
    (hp : Tendsto p_n atTop (𝓝 pHat)) (hc : Tendsto c_n atTop (𝓝 cHat)) :
    Tendsto (fun n ↦ sflRdtSphPhi d (m n) n (p_n n) (c_n n) 1) atTop
      (𝓝 (sflRdtSphQuad α d pHat cHat γSq 1)) := by
  have hB := tendsto_sflRdtInnerB_of_tendsto hp
  have hE := tendsto_sflRdtInnerExp_of_tendsto hc
  have hadm_ev : ∀ᶠ n in atTop,
      ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB (p_n n)) (sflRdtInnerExp (c_n n)) :=
    eventually_parisiThetaAdmissible_of_tendsto tendsto_const_nhds hB.1 hE hadm
  have hquad_lim : Tendsto (fun n ↦ sflRdtSphQuad ((m n : ℝ) / n) d (p_n n) (c_n n) γSq 1)
      atTop (𝓝 (sflRdtSphQuad α d pHat cHat γSq 1)) :=
    tendsto_sflRdtSphQuad_of_tendsto hm hp hc hcHat (by simpa only [one_mul] using hadm)
  have hup : ∀ᶠ n in atTop,
      sflRdtSphPhi d (m n) n (p_n n) (c_n n) 1 ≤
        sflRdtSphQuad ((m n : ℝ) / n) d (p_n n) (c_n n) γSq 1 := by
    filter_upwards [eventually_ge_atTop 1, hp_n, hc_n, hadm_ev] with n hn hpn hcn hadmn
    exact sflRdtSphPhi_le_sflRdtSphQuad hn (isSflRdtParams_of_p_c hpn hcn) hγ hadmn
  let θ₀ : ℝ := 2 * γSq
  let M₁_fn : ℕ → ℝ := fun n ↦
    (θ₀ / parisiThetaSeq θ₀ (sflRdtInnerB (p_n n)) (sflRdtInnerExp (c_n n))) ^ 2 *
      sflRdtB (p_n n) (Fin.last d) ^ 2 +
      θ₀ ^ 2 * parisiGibbsQuadSum θ₀ (sflRdtInnerB (p_n n)) (sflRdtInnerExp (c_n n))
  let M₂_fn : ℕ → ℝ := fun n ↦
    let C4 := parisiGibbsFourCoeffs θ₀ (sflRdtInnerB (p_n n)) (sflRdtInnerExp (c_n n))
    3 * C4.1 * sflRdtB (p_n n) (Fin.last d) ^ 4 +
      C4.2.1 * sflRdtB (p_n n) (Fin.last d) ^ 2 + C4.2.2
  let M₁_lim : ℝ :=
    (θ₀ / parisiThetaSeq θ₀ (sflRdtInnerB pHat) (sflRdtInnerExp cHat)) ^ 2 *
      sflRdtB pHat (Fin.last d) ^ 2 +
      θ₀ ^ 2 * parisiGibbsQuadSum θ₀ (sflRdtInnerB pHat) (sflRdtInnerExp cHat)
  let M₂_lim : ℝ :=
    let C4 := parisiGibbsFourCoeffs θ₀ (sflRdtInnerB pHat) (sflRdtInnerExp cHat)
    3 * C4.1 * sflRdtB pHat (Fin.last d) ^ 4 +
      C4.2.1 * sflRdtB pHat (Fin.last d) ^ 2 + C4.2.2
  have hΘ_lim := tendsto_parisiThetaSeq_eval (θ_n := fun _ ↦ θ₀) tendsto_const_nhds hB.1 hE
  have hΘ_ne := parisiThetaSeq_ne_zero_of_admissible hadm
  let x₀ : ℝ × (Fin d → ℝ) × (Fin d → ℝ) := (θ₀, sflRdtInnerB pHat, sflRdtInnerExp cHat)
  have hx_tend : Tendsto (fun n ↦ (θ₀, sflRdtInnerB (p_n n), sflRdtInnerExp (c_n n)))
      atTop (𝓝 x₀) := by
    rw [show x₀ = (θ₀, (sflRdtInnerB pHat, sflRdtInnerExp cHat)) from rfl,
      nhds_prod_eq, nhds_prod_eq]
    exact tendsto_const_nhds.prodMk ((tendsto_pi_nhds.mpr hB.1).prodMk (tendsto_pi_nhds.mpr hE))
  have hquad_sum_lim : Tendsto (fun n ↦
      parisiGibbsQuadSum θ₀ (sflRdtInnerB (p_n n)) (sflRdtInnerExp (c_n n))) atTop
      (𝓝 (parisiGibbsQuadSum θ₀ (sflRdtInnerB pHat) (sflRdtInnerExp cHat))) :=
    (continuousAt_parisiGibbsQuadSum_eval (θ := fun z : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ z.1)
      (a := fun z ↦ z.2.1) (m := fun z ↦ z.2.2) x₀ continuousAt_fst
      (fun i ↦ (continuous_apply i).continuousAt.comp (continuousAt_fst.comp continuousAt_snd))
      (fun i ↦ (continuous_apply i).continuousAt.comp (continuousAt_snd.comp continuousAt_snd))
      hadm).tendsto.comp hx_tend
  have hc4_cont := continuousAt_parisiGibbsFourCoeffs
    (θ := fun z : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ z.1)
    (a := fun z ↦ z.2.1) (m := fun z ↦ z.2.2) x₀ continuousAt_fst
    (fun i ↦ (continuous_apply i).continuousAt.comp (continuousAt_fst.comp continuousAt_snd))
    (fun i ↦ (continuous_apply i).continuousAt.comp (continuousAt_snd.comp continuousAt_snd)) hadm
  have hc4_1 := hc4_cont.1.tendsto.comp hx_tend
  have hc4_2 := hc4_cont.2.1.tendsto.comp hx_tend
  have hc4_3 := hc4_cont.2.2.tendsto.comp hx_tend
  have hM₁_lim : Tendsto M₁_fn atTop (𝓝 M₁_lim) :=
    (((tendsto_const_nhds.div hΘ_lim hΘ_ne).pow 2).mul (hB.2.pow 2)).add
      (tendsto_const_nhds.mul hquad_sum_lim)
  have hM₂_lim : Tendsto M₂_fn atTop (𝓝 M₂_lim) :=
    (((tendsto_const_nhds.mul hc4_1).mul (hB.2.pow 4)).add
      (hc4_2.mul (hB.2.pow 2))).add hc4_3
  have hstat_ev : 1 * (1 - α * (parisiGibbsQuadSum (1 * (2 * γSq)) (sflRdtInnerB pHat)
        (sflRdtInnerExp cHat) + pHat (Fin.castSucc (Fin.last d)) /
          parisiThetaSeq (1 * (2 * γSq)) (sflRdtInnerB pHat) (sflRdtInnerExp cHat) ^ 2)) = 0 :=
    (hasDerivAt_sflRdtSphQuad α hcHat (by simpa only [one_mul] using hadm)).unique hderiv
  have hplast : sflRdtB pHat (Fin.last d) ^ 2 = pHat (Fin.castSucc (Fin.last d)) := by
    rw [sflRdtB_sq (isSflRdtParams_of_p_c hpHat hcHat) (Fin.last d), Fin.succ_last, hpHat.2.1,
      sub_zero]
  have hαM₁ : α * M₁_lim = 4 * γSq ^ 2 := by
    have hsum1 : α * (parisiGibbsQuadSum θ₀ (sflRdtInnerB pHat) (sflRdtInnerExp cHat) +
        pHat (Fin.castSucc (Fin.last d)) /
          parisiThetaSeq θ₀ (sflRdtInnerB pHat) (sflRdtInnerExp cHat) ^ 2) = 1 := by
      simp only [one_mul] at hstat_ev; dsimp only [θ₀]; linarith
    dsimp only [M₁_lim]; rw [hplast]
    calc α * ((θ₀ / parisiThetaSeq θ₀ (sflRdtInnerB pHat) (sflRdtInnerExp cHat)) ^ 2 *
            pHat (Fin.castSucc (Fin.last d)) +
          θ₀ ^ 2 * parisiGibbsQuadSum θ₀ (sflRdtInnerB pHat) (sflRdtInnerExp cHat))
        = θ₀ ^ 2 * (α * (parisiGibbsQuadSum θ₀ (sflRdtInnerB pHat) (sflRdtInnerExp cHat) +
            pHat (Fin.castSucc (Fin.last d)) /
              parisiThetaSeq θ₀ (sflRdtInnerB pHat) (sflRdtInnerExp cHat) ^ 2)) := by ring
      _ = θ₀ ^ 2 * 1 := by rw [hsum1]
      _ = 4 * γSq ^ 2 := by dsimp only [θ₀]; ring
  let err_fn : ℕ → ℝ := fun n ↦
    (16 * γSq ^ 3)⁻¹ * (((m n : ℝ) / n) * M₂_fn n / (n : ℝ) +
      (((m n : ℝ) / n) * M₁_fn n - 4 * γSq ^ 2) ^ 2)
  have herr_lim : Tendsto err_fn atTop (𝓝 0) := by
    have h1' : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / n) * M₂_fn n * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (hm.mul hM₂_lim).mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h1 : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / n) * M₂_fn n / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [← div_eq_mul_inv] using h1'
    have h2 : Tendsto (fun n : ℕ ↦ (((m n : ℝ) / n) * M₁_fn n - 4 * γSq ^ 2) ^ 2) atTop (𝓝 0) := by
      have hsub := ((hm.mul hM₁_lim).sub_const (4 * γSq ^ 2)).pow 2
      simpa only [hαM₁, sub_self, zero_pow two_ne_zero] using hsub
    simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul (h1.add h2)
  have hlo_gap : ∀ᶠ n in atTop,
      sflRdtSphQuad ((m n : ℝ) / n) d (p_n n) (c_n n) γSq 1 -
        sflRdtSphPhi d (m n) n (p_n n) (c_n n) 1 ≤ err_fn n := by
    filter_upwards [eventually_ge_atTop 1, hp_n, hc_n, hadm_ev] with n hn hpn hcn hadmn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpar := isSflRdtParams_of_p_c hpn hcn
    rw [sflRdtSphQuad_eq_phi_sq hn hpar (Or.inl rfl) hγ.ne' (by simpa only [one_mul] using hadmn),
      sflRdtSphPhi_apply,
      sflRdtPhi_fst_eq hpar (fun w ↦ (1 : ℝ) * √(n : ℝ) * ‖sflRdtUVec (p_n n) w‖),
      sflRdtPhi_fst_eq hpar
        (fun w ↦ (1 : ℝ) * (‖sflRdtUVec (p_n n) w‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ)))]
    let μm := Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1
    let μd := fun _ : Fin d ↦ μm
    let U : (Fin (m n) → ℝ) → (Fin d → Fin (m n) → ℝ) → EuclideanSpace ℝ (Fin (m n)) :=
      fun u_out v ↦ sflRdtUVec (p_n n) (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)
    let F : (Fin (m n) → ℝ) → (Fin d → Fin (m n) → ℝ) → ℝ :=
      fun u_out v ↦ (1 : ℝ) * √(n : ℝ) * ‖U u_out v‖
    let G : (Fin (m n) → ℝ) → (Fin d → Fin (m n) → ℝ) → ℝ :=
      fun u_out v ↦ (1 : ℝ) * (‖U u_out v‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))
    let B : (Fin (m n) → ℝ) → (Fin d → Fin (m n) → ℝ) → ℝ :=
      fun u_out v ↦ (‖U u_out v‖ ^ 2 - 4 * γSq ^ 2 * (n : ℝ)) ^ 2 / (16 * γSq ^ 3 * (n : ℝ))
    have hpt (u_out : Fin (m n) → ℝ) (v : Fin d → Fin (m n) → ℝ) :
        F u_out v ≤ G u_out v ∧ G u_out v - F u_out v ≤ B u_out v := by
      have hr : 0 ≤ ‖U u_out v‖ := norm_nonneg _
      have hbn : 0 < 2 * γSq * √(n : ℝ) := by positivity
      have hsq_n : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      refine ⟨by simpa only [F, G, one_mul] using
        sflRdtUVec_norm_le_quad (n := n) (p_n n) hγ u_out v, ?_⟩
      have hden : 0 < 16 * γSq ^ 3 * (n : ℝ) := by positivity
      rw [← sub_nonneg]
      set r := ‖U u_out v‖
      set b := √(n : ℝ)
      have hb_sq : (n : ℝ) = b ^ 2 := hsq_n.symm
      have hb_pos : 0 < b := Real.sqrt_pos.mpr hn_pos
      have hdiff_id : B u_out v - (G u_out v - F u_out v) =
          (r - 2 * γSq * b) ^ 2 * ((r + 2 * γSq * b) ^ 2 - 4 * γSq ^ 2 * (n : ℝ)) /
            (16 * γSq ^ 3 * (n : ℝ)) := by
        change (r ^ 2 - 4 * γSq ^ 2 * (n : ℝ)) ^ 2 / (16 * γSq ^ 3 * (n : ℝ)) -
            (1 * (r ^ 2 / (4 * γSq) + γSq * (n : ℝ)) - 1 * b * r) = _
        rw [hb_sq]; field_simp [hb_pos.ne', hγ.ne']; ring
      rw [hdiff_id]
      refine div_nonneg (mul_nonneg (sq_nonneg _) ?_) hden.le
      nlinarith [mul_nonneg hr (Real.sqrt_nonneg n), hsq_n]
    have hgb := gibbs_uVec_sq_sub_mean_le (m := m n) (n := n) hγ hcn hadmn
    have hB_int (u_out : Fin (m n) → ℝ) : ParisiGibbsIntegrable μd (sflRdtInnerExp (c_n n))
        (G u_out) (B u_out) := by
      have h1 : B u_out = fun v ↦ (16 * γSq ^ 3 * (n : ℝ))⁻¹ *
          (‖U u_out v‖ ^ 2 - 4 * γSq ^ 2 * (n : ℝ)) ^ 2 := funext fun v ↦ div_eq_inv_mul _ _
      rw [h1]
      exact (parisiGibbsIntegral_const_mul_H μd (sflRdtInnerExp (c_n n)) _
        (by simpa only [G, one_mul] using hgb.1 u_out)).1
    have hG_casc (u_out) :=
      (sflRdtQuad_cascade_eval (m := m n) (n := n) hpar (Or.inl rfl) hγ.ne'
        (by simpa only [one_mul] using hadmn) u_out).1
    have hF_casc (u_out) :=
      parisiCascadeIntegrable_of_le μd (sflRdtInnerExp (c_n n)) (sflRdtInnerExp_pos hpar)
        (measurable_sflRdtUVec_norm_slice (p_n n) _ u_out) (fun v ↦ (hpt u_out v).1) (hG_casc u_out)
    have hGm (u_out : Fin (m n) → ℝ) : Measurable (G u_out) := by
      refine (continuous_const.mul ((continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ ?_))).pow 2 |>.div_const _ |>.add continuous_const)).measurable
      rw [show (fun v : Fin d → Fin (m n) → ℝ ↦ ∑ k, sflRdtB (p_n n) k *
          Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i) =
        fun v ↦ sflRdtB (p_n n) (Fin.last d) * u_out i +
          ∑ l : Fin d, sflRdtInnerB (p_n n) l * v l i from funext fun v ↦
        sflRdtUVec_coord_eq (p_n n) v u_out i]
      exact continuous_const.add (continuous_finsetSum _ fun l _ ↦
        continuous_const.mul ((continuous_apply i).comp (continuous_apply l)))
    have hFm (u_out : Fin (m n) → ℝ) : Measurable (fun v ↦ G u_out v - F u_out v) :=
      (hGm u_out).sub (measurable_sflRdtUVec_norm_slice (p_n n) _ u_out)
    have hdiff_int (u_out) := parisiGibbsIntegrable_of_le μd (sflRdtInnerExp (c_n n))
      (hGm u_out) (hFm u_out)
      (fun v ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (hpt u_out v).1)]
        exact (hpt u_out v).2)
      (hB_int u_out)
    have hpt_int (u_out : Fin (m n) → ℝ) :
        parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (G u_out) -
          parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (F u_out) ≤
        (16 * γSq ^ 3 * (n : ℝ))⁻¹ * parisiGibbsIntegral μd (sflRdtInnerExp (c_n n))
          (fun v ↦ ‖U u_out v‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))
          (fun v ↦ (‖U u_out v‖ ^ 2 - 4 * γSq ^ 2 * (n : ℝ)) ^ 2) := by
      have h1 := parisiCascadeSeq_sub_le_parisiGibbsIntegral μd (sflRdtInnerExp (c_n n))
        (sflRdtInnerExp_pos hpar) (fun v ↦ (hpt u_out v).1) (hF_casc u_out) (hG_casc u_out)
        (hdiff_int u_out)
      have h2 := parisiGibbsIntegral_mono_H μd (sflRdtInnerExp (c_n n))
        (fun v ↦ (hpt u_out v).2) (hdiff_int u_out) (hB_int u_out)
      have h3 := parisiGibbsIntegral_const_mul_H μd (sflRdtInnerExp (c_n n))
        (16 * γSq ^ 3 * (n : ℝ))⁻¹ (by simpa only [G, one_mul] using hgb.1 u_out)
      have hB_eq : (fun v ↦ (16 * γSq ^ 3 * (n : ℝ))⁻¹ *
          (‖U u_out v‖ ^ 2 - 4 * γSq ^ 2 * (n : ℝ)) ^ 2) = B u_out :=
        funext fun v ↦ (div_eq_inv_mul _ _).symm
      calc parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (G u_out) -
            parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (F u_out)
          ≤ parisiGibbsIntegral μd (sflRdtInnerExp (c_n n)) (G u_out)
              (fun v ↦ G u_out v - F u_out v) := h1
        _ ≤ parisiGibbsIntegral μd (sflRdtInnerExp (c_n n)) (G u_out) (B u_out) := h2
        _ = (16 * γSq ^ 3 * (n : ℝ))⁻¹ * parisiGibbsIntegral μd (sflRdtInnerExp (c_n n))
              (fun v ↦ ‖U u_out v‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))
              (fun v ↦ (‖U u_out v‖ ^ 2 - 4 * γSq ^ 2 * (n : ℝ)) ^ 2) := by
            rw [← hB_eq]; dsimp only [G]; simp_rw [one_mul]; exact h3.2
    have hG_out := integrable_parisiCascadeSeq_quad_out (m := m n) (n := n) hpar (Or.inl rfl)
      hγ.ne' (by simpa only [one_mul] using hadmn)
    have hF_nn (u_out) : 0 ≤ parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (F u_out) :=
      (parisiCascadeSeq_const _ _ (sflRdtInnerExp_ne_zero hpar) 0).symm.le.trans
        (parisiCascadeSeq_mono _ _ (sflRdtInnerExp_pos hpar)
          (fun v ↦ by dsimp only [F]; positivity)
          (parisiCascadeIntegrable_const _ _ (sflRdtInnerExp_ne_zero hpar) 0) (hF_casc u_out))
    have hF_out : Integrable (fun u_out ↦
        parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (F u_out)) μm :=
      hG_out.mono'
        (measurable_parisiCascadeSeq_uVec_norm (m := m n) (p_n n) (c_n n) _).aestronglyMeasurable
        (ae_of_all _ fun u_out ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn u_out)]
          exact parisiCascadeSeq_mono _ _ (sflRdtInnerExp_pos hpar) (fun v ↦ (hpt u_out v).1)
            (hF_casc u_out) (hG_casc u_out))
    calc (n : ℝ)⁻¹ * ∫ u_out, parisiCascadeSeq μd (sflRdtInnerExp (c_n n))
            (fun v ↦ (1 : ℝ) * (‖U u_out v‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))) ∂μm -
          (n : ℝ)⁻¹ * ∫ u_out, parisiCascadeSeq μd (sflRdtInnerExp (c_n n))
            (fun v ↦ (1 : ℝ) * √(n : ℝ) * ‖U u_out v‖) ∂μm
        = (n : ℝ)⁻¹ * ∫ u_out, (parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (G u_out) -
            parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (F u_out)) ∂μm := by
          rw [← mul_sub, ← integral_sub hG_out hF_out]
      _ ≤ (n : ℝ)⁻¹ * ∫ u_out, (16 * γSq ^ 3 * (n : ℝ))⁻¹ *
            parisiGibbsIntegral μd (sflRdtInnerExp (c_n n))
              (fun v ↦ ‖U u_out v‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))
              (fun v ↦ (‖U u_out v‖ ^ 2 - 4 * γSq ^ 2 * (n : ℝ)) ^ 2) ∂μm := by
          refine mul_le_mul_of_nonneg_left (integral_mono (hG_out.sub hF_out)
            (hgb.2.1.const_mul _) hpt_int) (inv_nonneg.mpr hn_pos.le)
      _ = (16 * γSq ^ 3 * (n : ℝ) ^ 2)⁻¹ * ∫ u_out,
            parisiGibbsIntegral μd (sflRdtInnerExp (c_n n))
              (fun v ↦ ‖U u_out v‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ))
              (fun v ↦ (‖U u_out v‖ ^ 2 - 4 * γSq ^ 2 * (n : ℝ)) ^ 2) ∂μm := by
          rw [integral_const_mul]; ring
      _ ≤ (16 * γSq ^ 3 * (n : ℝ) ^ 2)⁻¹ * ((m n : ℝ) * M₂_fn n +
            ((m n : ℝ) * M₁_fn n - 4 * γSq ^ 2 * (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hgb.2.2 (by positivity)
      _ = err_fn n := by
          dsimp only [err_fn]; field_simp [hn_pos.ne', hγ.ne']
  have hlo : Tendsto (fun n ↦ sflRdtSphQuad ((m n : ℝ) / n) d (p_n n) (c_n n) γSq 1 - err_fn n)
      atTop (𝓝 (sflRdtSphQuad α d pHat cHat γSq 1)) := by
    simpa only [sub_zero] using hquad_lim.sub herr_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hquad_lim
    (hlo_gap.mono fun n h ↦ by linarith) hup

private lemma integral_abs_sum_sq_sub_one_le (m : ℕ) :
    ∫ u : Fin m → ℝ, |∑ i : Fin m, (u i ^ 2 - 1)|
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ≤ √(2 * (m : ℝ)) := by
  let μ := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have hprob : IsProbabilityMeasure μ := inferInstance
  let Z : (Fin m → ℝ) → ℝ := fun u ↦ ∑ i : Fin m, (u i ^ 2 - 1)
  have hg2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
  have hg1_int : Integrable (fun z : ℝ ↦ z ^ 2 - 1) (gaussianReal 0 1) :=
    hg2.sub (integrable_const 1)
  have hg1_mean : ∫ z : ℝ, (z ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
    rw [integral_sub (f := fun z : ℝ ↦ z ^ 2) (g := fun _ ↦ (1 : ℝ)) hg2 (integrable_const 1),
      show ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 from by
        simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1,
      integral_const, probReal_univ, one_smul, sub_self]
  have hpair (i j : Fin m) :
      Integrable (fun u : Fin m → ℝ ↦ (u i ^ 2 - 1) * (u j ^ 2 - 1)) μ ∧
        ∫ u : Fin m → ℝ, (u i ^ 2 - 1) * (u j ^ 2 - 1) ∂μ = if i = j then 2 else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have h4 := integrable_eval_pow_four_gaussianReal i
      have h2 := integrable_eval_sq_gaussianReal i
      rw [show (fun u : Fin m → ℝ ↦ (u i ^ 2 - 1) * (u i ^ 2 - 1)) =
          fun u ↦ u i ^ 4 - 2 * u i ^ 2 + 1 from funext fun _ ↦ by ring]
      refine ⟨(h4.sub (h2.const_mul 2)).add (integrable_const 1), ?_⟩
      rw [integral_add (f := fun u : Fin m → ℝ ↦ u i ^ 4 - 2 * u i ^ 2) (g := fun _ ↦ (1 : ℝ))
          (h4.sub (h2.const_mul 2)) (integrable_const 1),
        integral_sub (f := fun u : Fin m → ℝ ↦ u i ^ 4) (g := fun u ↦ 2 * u i ^ 2)
          h4 (h2.const_mul 2), integral_const_mul, integral_eval_pow_four_gaussianReal i,
        integral_eval_sq_gaussianReal i, integral_const, probReal_univ, one_smul]
      norm_num
    · simp only [hij, ite_false]
      have hp := integral_prod_eval_two hij hg1_int
      exact ⟨hp.1, hp.2.trans (by rw [hg1_mean]; norm_num)⟩
  have hZ2_rew : (fun u : Fin m → ℝ ↦ Z u ^ 2) = fun u ↦
      ∑ q : Fin m × Fin m, (u q.1 ^ 2 - 1) * (u q.2 ^ 2 - 1) :=
    funext fun u ↦ by dsimp only [Z]; rw [sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  have hZ2_int : Integrable (fun u : Fin m → ℝ ↦ Z u ^ 2) μ := by
    rw [hZ2_rew]; exact integrable_finsetSum Finset.univ fun q _ ↦ (hpair q.1 q.2).1
  have hZ2_eq : ∫ u : Fin m → ℝ, Z u ^ 2 ∂μ = 2 * (m : ℝ) := by
    rw [hZ2_rew, integral_finsetSum _ fun q _ ↦ (hpair q.1 q.2).1]
    simp_rw [fun q : Fin m × Fin m ↦ (hpair q.1 q.2).2, Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq]; ring
  have hZm : Measurable Z := measurable_finset_sum_eval Finset.univ fun i _ ↦
    ((continuous_apply i).pow 2 |>.sub continuous_const).measurable
  have hZabs_int : Integrable (fun u : Fin m → ℝ ↦ |Z u|) μ := by
    refine ((integrable_const (1 : ℝ)).add hZ2_int).mono'
      (continuous_abs.measurable.comp hZm).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have hsq := sq_nonneg (|Z u| - 1); rw [sub_sq, one_pow, mul_one, sq_abs] at hsq
    change |Z u| ≤ 1 + Z u ^ 2; linarith [hsq, abs_nonneg (Z u)]
  let t : ℝ := ∫ u : Fin m → ℝ, |Z u| ∂μ
  have hvar : 0 ≤ ∫ u : Fin m → ℝ, (|Z u| - t) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_eq : ∫ u : Fin m → ℝ, (|Z u| - t) ^ 2 ∂μ = ∫ u : Fin m → ℝ, Z u ^ 2 ∂μ - t ^ 2 := by
    rw [show (fun u : Fin m → ℝ ↦ (|Z u| - t) ^ 2) =
        fun u ↦ (Z u ^ 2 - (2 * t) * |Z u|) + t ^ 2 from funext fun u ↦ by
      rw [sub_sq, sq_abs]; ring,
      integral_add (f := fun u : Fin m → ℝ ↦ Z u ^ 2 - (2 * t) * |Z u|) (g := fun _ ↦ t ^ 2)
        (hZ2_int.sub (hZabs_int.const_mul _)) (integrable_const _),
      integral_sub (f := fun u : Fin m → ℝ ↦ Z u ^ 2) (g := fun u ↦ (2 * t) * |Z u|)
        hZ2_int (hZabs_int.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change _ - 2 * t * t + t ^ 2 = _; ring
  rw [hvar_eq, hZ2_eq, sub_nonneg] at hvar
  calc t = √(t ^ 2) := (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)).symm
    _ ≤ √(2 * (m : ℝ)) := Real.sqrt_le_sqrt hvar

private lemma tendsto_sflRdtSphPhi_of_tendsto_neg {d : ℕ} {m : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α))
    {pHat cHat : Fin (d + 2) → ℝ}
    (hpHat : pHat 0 = 1 ∧ pHat (Fin.last (d + 1)) = 0 ∧ Antitone pHat)
    (hcHat : IsSflRdtCParams d cHat) {γSq : ℝ} (hγ : 0 < γSq)
    (hderiv : HasDerivAt (fun γ ↦ sflRdtSphQuad α d pHat cHat γ (-1)) 0 γSq)
    {p_n c_n : ℕ → Fin (d + 2) → ℝ}
    (hp_n : ∀ᶠ n in atTop, p_n n 0 = 1 ∧ p_n n (Fin.last (d + 1)) = 0 ∧ Antitone (p_n n))
    (hc_n : ∀ᶠ n in atTop, IsSflRdtCParams d (c_n n))
    (hp : Tendsto p_n atTop (𝓝 pHat)) (hc : Tendsto c_n atTop (𝓝 cHat)) :
    Tendsto (fun n ↦ sflRdtSphPhi d (m n) n (p_n n) (c_n n) (-1)) atTop
      (𝓝 (sflRdtSphQuad α d pHat cHat γSq (-1))) := by
  have hB := tendsto_sflRdtInnerB_of_tendsto hp
  have hE := tendsto_sflRdtInnerExp_of_tendsto hc
  have hadmHat :
      ParisiThetaAdmissible (-1 * (2 * γSq)) (sflRdtInnerB pHat) (sflRdtInnerExp cHat) :=
    (parisiThetaSeq_neg_of_neg _ _ (by linarith) fun i ↦ (hcHat.2.2 (Fin.rev i)).le).1
  have hquad_lim := tendsto_sflRdtSphQuad_of_tendsto hm hp hc hcHat hadmHat
  have hlo : ∀ᶠ n in atTop,
      sflRdtSphQuad ((m n : ℝ) / n) d (p_n n) (c_n n) γSq (-1) ≤
        sflRdtSphPhi d (m n) n (p_n n) (c_n n) (-1) := by
    filter_upwards [eventually_ge_atTop 1, hp_n, hc_n] with n hn hpn hcn
    exact sflRdtSphQuad_le_sflRdtSphPhi hn (isSflRdtParams_of_p_c hpn hcn) hγ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L : ℝ := sflRdtSphQuad α d pHat cHat γSq (-1)
  let M : ℝ := |L| + 1
  let δ : ℝ := min 1 ε
  have hδ : 0 < δ := lt_min zero_lt_one hε
  let K : ℕ := Nat.ceil (M / δ) + 1
  let γ : Fin K → ℝ := fun j ↦ ((j : ℝ) + 1 / 2) * δ / 2
  have hγ_pos (j : Fin K) : 0 < γ j := by dsimp only [γ]; positivity
  have hM_le_L : -M ≤ L := by dsimp only [M]; linarith [neg_abs_le L]
  have hp_last_nn : 0 ≤ pHat (Fin.castSucc (Fin.last d)) :=
    hpHat.2.1 ▸ hpHat.2.2 (Fin.le_last _)
  have hquad_max (j : Fin K) : sflRdtSphQuad α d pHat cHat (γ j) (-1) ≤ L :=
    sflRdtSphQuad_le_max_of_hasDerivAt_neg hα.le hp_last_nn hcHat hγ hderiv (hγ_pos j)
  have hquad_all_ev : ∀ᶠ n in atTop, ∀ j : Fin K,
      sflRdtSphQuad ((m n : ℝ) / n) d (p_n n) (c_n n) (γ j) (-1) + δ / 4 ≤ L + ε / 2 :=
    eventually_all.mpr fun j ↦ by
      have hadm_j := (parisiThetaSeq_neg_of_neg (θ₀ := -1 * (2 * γ j)) (sflRdtInnerB pHat)
        (sflRdtInnerExp cHat) (by linarith [hγ_pos j]) fun i ↦ (hcHat.2.2 (Fin.rev i)).le).1
      filter_upwards [(tendsto_sflRdtSphQuad_of_tendsto hm hp hc hcHat hadm_j (γ := γ j)
        ).eventually (eventually_lt_nhds (lt_add_of_pos_right _ (by linarith : 0 < ε / 4)))]
        with n hn
      have : δ / 4 ≤ ε / 4 := by dsimp only [δ]; linarith [min_le_right 1 ε]
      linarith [hquad_max j]
  have hlo_ev : ∀ᶠ n in atTop, L - ε < sflRdtSphQuad ((m n : ℝ) / n) d (p_n n) (c_n n) γSq (-1) :=
    hquad_lim.eventually (eventually_gt_nhds (sub_lt_self L hε))
  let cTail_fn : ℕ → ℝ := fun n ↦
    (∑ i : Fin d, (sflRdtInnerExp (c_n n) i)⁻¹) * Real.log ((K + 1 : ℕ) : ℝ)
  have hcTail_lim : Tendsto cTail_fn atTop (𝓝
      ((∑ i : Fin d, (sflRdtInnerExp cHat i)⁻¹) * Real.log ((K + 1 : ℕ) : ℝ))) :=
    (tendsto_finset_sum_eval Finset.univ fun i _ ↦
      (hE i).inv₀ (hcHat.2.2 (Fin.rev i)).ne').mul tendsto_const_nhds
  let coeff_j : Fin K → ℕ → ℝ := fun j n ↦
    sflRdtB (p_n n) (Fin.last d) ^ 2 /
      (2 * parisiThetaSeq (-1 * (2 * γ j)) (sflRdtInnerB (p_n n)) (sflRdtInnerExp (c_n n)))
  have hcoeff_all_ev : ∀ᶠ n in atTop, ∀ j : Fin K,
      |coeff_j j n| * √(2 * ((m n : ℝ) / n) / (n : ℝ)) < ε / (4 * ((K : ℝ) + 1)) :=
    eventually_all.mpr fun j ↦ by
      have hΘj_lim := tendsto_parisiThetaSeq_eval (θ_n := fun _ ↦ -1 * (2 * γ j))
        tendsto_const_nhds hB.1 hE
      have hΘj_ne : parisiThetaSeq (-1 * (2 * γ j)) (sflRdtInnerB pHat) (sflRdtInnerExp cHat) ≠ 0 :=
        (lt_of_le_of_lt (parisiThetaSeq_neg_of_neg _ _ (by linarith [hγ_pos j])
          fun i ↦ (hcHat.2.2 (Fin.rev i)).le).2 (by linarith [hγ_pos j])).ne
      have hcj_lim := (hB.2.pow 2).div (tendsto_const_nhds.mul hΘj_lim)
        (mul_ne_zero two_ne_zero hΘj_ne)
      have harg : Tendsto (fun n : ℕ ↦ 2 * ((m n : ℝ) / n) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hm).mul
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hrad_lim : Tendsto (fun n : ℕ ↦ √(2 * ((m n : ℝ) / n) / (n : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero, ← div_eq_mul_inv] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp harg)
      have hterm := hcj_lim.abs.mul hrad_lim
      rw [mul_zero] at hterm
      exact hterm.eventually
        (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / (4 * ((K : ℝ) + 1))))
  have hcTail_div_ev : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * cTail_fn n < ε / 4 := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * cTail_fn n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul hcTail_lim
    exact hdiv.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 4))
  have hev : ∀ᶠ n in atTop,
      |sflRdtSphPhi d (m n) n (p_n n) (c_n n) (-1) - L| < ε := by
    filter_upwards [eventually_ge_atTop 1, hp_n, hc_n, hlo, hlo_ev, hquad_all_ev,
      hcoeff_all_ev, hcTail_div_ev] with n hn hpn hcn hlo_n hlo_ev_n hq_all hc_all htail_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpar := isSflRdtParams_of_p_c hpn hcn
    let μm := Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1
    let μd := fun _ : Fin d ↦ μm
    let U : (Fin (m n) → ℝ) → (Fin d → Fin (m n) → ℝ) → EuclideanSpace ℝ (Fin (m n)) :=
      fun u_out v ↦ sflRdtUVec (p_n n) (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
        (fun j ↦ v (Fin.rev j)) u_out)
    let H : (Fin (m n) → ℝ) → (Fin d → Fin (m n) → ℝ) → ℝ :=
      fun u_out v ↦ (-1 : ℝ) * √(n : ℝ) * ‖U u_out v‖
    let S : Finset (Option (Fin K)) := Finset.univ
    have hS : S.Nonempty := ⟨none, Finset.mem_univ none⟩
    let G : Option (Fin K) → (Fin (m n) → ℝ) → (Fin d → Fin (m n) → ℝ) → ℝ
      | none, _, _ => -M * (n : ℝ)
      | some j, u_out, v =>
          (-1 : ℝ) * (‖U u_out v‖ ^ 2 / (4 * γ j) + γ j * (n : ℝ)) + (δ / 4) * (n : ℝ)
    have hdom (u_out : Fin (m n) → ℝ) (v : Fin d → Fin (m n) → ℝ) :
        H u_out v ≤ S.sup' hS (fun ω ↦ G ω u_out v) := by
      let r : ℝ := ‖U u_out v‖ / √(n : ℝ)
      have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hr_eq : √(n : ℝ) * ‖U u_out v‖ = r * (n : ℝ) := by
        dsimp only [r]; field_simp [hsn]; rw [Real.sq_sqrt hn_pos.le]; ring
      by_cases hrM : r ≤ M
      · have hKlt : r / δ < (K : ℝ) := by
          have hceil : M / δ ≤ (Nat.ceil (M / δ) : ℝ) := Nat.le_ceil _
          have hk_eq : (K : ℝ) = (Nat.ceil (M / δ) : ℝ) + 1 := by simp [K]
          have : r / δ ≤ M / δ := div_le_div_of_nonneg_right hrM hδ.le
          linarith
        have hfl_lt : Nat.floor (r / δ) < K := (Nat.floor_lt (div_nonneg hr_nn hδ.le)).mpr hKlt
        let j : Fin K := ⟨Nat.floor (r / δ), hfl_lt⟩
        have hj_le : (j : ℝ) ≤ r / δ := Nat.floor_le (div_nonneg hr_nn hδ.le)
        have hj_lt : r / δ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have habs : |r - 2 * γ j| ≤ δ / 2 := by
          have h1 : (j : ℝ) * δ ≤ r := (le_div_iff₀ hδ).mp hj_le
          have h2 : r < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hj_lt
          have h2γ : 2 * γ j = ((j : ℝ) + 1 / 2) * δ := by dsimp only [γ]; ring
          rw [h2γ, abs_le]; constructor <;> linarith
        have h4γ : δ ≤ 4 * γ j := by
          have hjn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
          dsimp only [γ]; nlinarith
        have hsq_err : (r - 2 * γ j) ^ 2 / (4 * γ j) ≤ δ / 4 := by
          calc (r - 2 * γ j) ^ 2 / (4 * γ j)
              ≤ (δ / 2) ^ 2 / (4 * γ j) := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                exact sq_le_sq.mpr (by rwa [abs_of_pos (half_pos hδ)])
            _ ≤ (δ / 2) ^ 2 / δ := div_le_div_of_nonneg_left (sq_nonneg _) hδ h4γ
            _ = δ / 4 := by field_simp [hδ.ne']; ring
        have hbranch : H u_out v ≤ G (some j) u_out v := by
          have hU_eq : ‖U u_out v‖ ^ 2 / (4 * γ j) + γ j * (n : ℝ) =
              (r ^ 2 / (4 * γ j) + γ j) * (n : ℝ) := by
            dsimp only [r]; field_simp [hsn]; rw [Real.sq_sqrt hn_pos.le]; ring
          dsimp only [H, G]
          rw [show (-1 : ℝ) * √(n : ℝ) * ‖U u_out v‖ = -(√(n : ℝ) * ‖U u_out v‖) by ring,
            show (-1 : ℝ) * (‖U u_out v‖ ^ 2 / (4 * γ j) + γ j * (n : ℝ)) =
              -(‖U u_out v‖ ^ 2 / (4 * γ j) + γ j * (n : ℝ)) by ring, hr_eq, hU_eq]
          have hstep : -r ≤ -(r ^ 2 / (4 * γ j) + γ j) + δ / 4 := by
            have hid : -(r ^ 2 / (4 * γ j) + γ j) + r = -((r - 2 * γ j) ^ 2 / (4 * γ j)) := by
              field_simp [(hγ_pos j).ne']; ring
            linarith
          nlinarith [hn_pos.le]
        exact hbranch.trans (Finset.le_sup' (fun ω ↦ G ω u_out v) (Finset.mem_univ (some j)))
      · push Not at hrM
        have hbranch : H u_out v ≤ G none u_out v := by
          dsimp only [H, G]
          rw [show (-1 : ℝ) * √(n : ℝ) * ‖U u_out v‖ = -(√(n : ℝ) * ‖U u_out v‖) by ring, hr_eq]
          nlinarith [hn_pos.le]
        exact hbranch.trans (Finset.le_sup' (fun ω ↦ G ω u_out v) (Finset.mem_univ none))
    have hH_int (u_out : Fin (m n) → ℝ) :
        ParisiCascadeIntegrable μd (sflRdtInnerExp (c_n n)) (H u_out) :=
      parisiCascadeIntegrable_of_le μd (sflRdtInnerExp (c_n n)) (sflRdtInnerExp_pos hpar)
        (measurable_sflRdtUVec_norm_slice (p_n n) _ u_out)
        (fun v ↦ mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (Real.sqrt_nonneg _)) (norm_nonneg _))
        (parisiCascadeIntegrable_const _ _ (sflRdtInnerExp_ne_zero hpar) 0)
    have hadm_j (j : Fin K) : ParisiThetaAdmissible (-1 * (2 * γ j))
        (sflRdtInnerB (p_n n)) (sflRdtInnerExp (c_n n)) :=
      (parisiThetaSeq_neg_of_neg _ _ (by linarith [hγ_pos j])
        fun i ↦ (hpar.c_inner_pos (Fin.rev i)).le).1
    have hG_int (ω : Option (Fin K)) (u_out : Fin (m n) → ℝ) :
        ParisiCascadeIntegrable μd (sflRdtInnerExp (c_n n)) (G ω u_out) := by
      cases ω with
      | none => exact parisiCascadeIntegrable_const _ _ (sflRdtInnerExp_ne_zero hpar) _
      | some j =>
          exact parisiCascadeIntegrable_add_const _ _ (sflRdtInnerExp_ne_zero hpar)
            (sflRdtQuad_cascade_eval (m := m n) (n := n) hpar (Or.inr rfl)
              (hγ_pos j).ne' (hadm_j j) u_out).1 _
    let Q : Option (Fin K) → (Fin (m n) → ℝ) → ℝ :=
      fun ω u_out ↦ parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (G ω u_out)
    have hQ_none : Q none = fun _ ↦ -M * (n : ℝ) :=
      funext fun _ ↦ parisiCascadeSeq_const _ _ (sflRdtInnerExp_ne_zero hpar) _
    have hQ_some_add (j : Fin K) (u_out : Fin (m n) → ℝ) :
        Q (some j) u_out = parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (fun v ↦ (-1 : ℝ) *
          (‖U u_out v‖ ^ 2 / (4 * γ j) + γ j * (n : ℝ))) + (δ / 4) * (n : ℝ) :=
      parisiCascadeSeq_add_const _ _ (sflRdtInnerExp_ne_zero hpar)
        (sflRdtQuad_cascade_eval (m := m n) (n := n) hpar (Or.inr rfl)
          (hγ_pos j).ne' (hadm_j j) u_out).1 _
    have hQ_int (ω : Option (Fin K)) : Integrable (Q ω) μm := by
      cases ω with
      | none => rw [hQ_none]; exact integrable_const _
      | some j =>
          rw [show Q (some j) = _ from funext (hQ_some_add j)]
          exact (integrable_parisiCascadeSeq_quad_out (m := m n) (n := n) hpar (Or.inr rfl)
            (hγ_pos j).ne' (hadm_j j)).add (integrable_const _)
    let E : Option (Fin K) → ℝ := fun ω ↦ ∫ u_out, Q ω u_out ∂μm
    have hQ_dev_int (ω : Option (Fin K)) : Integrable (fun u_out ↦ |Q ω u_out - E ω|) μm :=
      ((hQ_int ω).sub (integrable_const _)).abs
    have hH_casc (u_out : Fin (m n) → ℝ) :
        parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (H u_out) ≤
          cTail_fn n + (S.sup' hS E + ∑ ω ∈ S, |Q ω u_out - E ω|) := by
      have h1 := parisiCascadeSeq_le_sum_log_add_sup μd (sflRdtInnerExp (c_n n))
        (sflRdtInnerExp_pos hpar) S hS (hdom u_out) (hH_int u_out) (fun ω _ ↦ hG_int ω u_out)
      have hcard : S.card = K + 1 := by simp [S]
      have hc_eq : (∑ i : Fin d, (sflRdtInnerExp (c_n n) i)⁻¹) * Real.log (S.card : ℝ) =
          cTail_fn n := by rw [hcard]
      rw [hc_eq] at h1
      have hsup_bd : S.sup' hS (fun ω ↦ Q ω u_out) ≤ S.sup' hS E + ∑ ω ∈ S, |Q ω u_out - E ω| := by
        obtain ⟨ω₀, hω₀, hsup_eq⟩ := Finset.exists_mem_eq_sup' hS (fun ω ↦ Q ω u_out)
        rw [hsup_eq]
        have hE_le : E ω₀ ≤ S.sup' hS E := Finset.le_sup' E hω₀
        have hd_le : |Q ω₀ u_out - E ω₀| ≤ ∑ ω ∈ S, |Q ω u_out - E ω| :=
          Finset.single_le_sum (f := fun ω ↦ |Q ω u_out - E ω|) (fun ω _ ↦ abs_nonneg _) hω₀
        linarith [le_abs_self (Q ω₀ u_out - E ω₀)]
      linarith [h1, hsup_bd]
    have hH_out : Integrable (fun u_out ↦
        parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (H u_out)) μm := by
      have hH_np (u_out) : parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (H u_out) ≤ 0 :=
        (parisiCascadeSeq_mono _ _ (sflRdtInnerExp_pos hpar)
          (fun v ↦ mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
            (Real.sqrt_nonneg _)) (norm_nonneg _))
          (hH_int u_out) (parisiCascadeIntegrable_const _ _ (sflRdtInnerExp_ne_zero hpar) 0)).trans
          (parisiCascadeSeq_const _ _ (sflRdtInnerExp_ne_zero hpar) 0).le
      have hF_bd := (sflRdtQuad_cascade_eval (m := m n) (n := n) hpar (Or.inr rfl) hγ.ne'
        (parisiThetaSeq_neg_of_neg _ _ (by linarith) fun i ↦ (hpar.c_inner_pos (Fin.rev i)).le).1)
      have hF_out := integrable_parisiCascadeSeq_quad_out (m := m n) (n := n) hpar (Or.inr rfl)
        hγ.ne' (parisiThetaSeq_neg_of_neg _ _ (by linarith)
          fun i ↦ (hpar.c_inner_pos (Fin.rev i)).le).1
      exact hF_out.mono
        (measurable_parisiCascadeSeq_uVec_norm (m := m n) (p_n n) (c_n n) _).aestronglyMeasurable
        (ae_of_all _ fun u_out ↦ by
          have hfg : ∀ v, (-1 : ℝ) * (‖U u_out v‖ ^ 2 / (4 * γSq) + γSq * (n : ℝ)) ≤
              H u_out v := fun v ↦ by linarith [sflRdtUVec_norm_le_quad (n := n) (p_n n) hγ u_out v]
          have hle := parisiCascadeSeq_mono μd _ (sflRdtInnerExp_pos hpar) hfg (hF_bd u_out).1
            (hH_int u_out)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (hH_np u_out),
            abs_of_nonpos (hle.trans (hH_np u_out))]
          exact neg_le_neg hle)
    have hRHS_int : Integrable (fun u_out ↦
        cTail_fn n + (S.sup' hS E + ∑ ω ∈ S, |Q ω u_out - E ω|)) μm :=
      (integrable_const _).add ((integrable_const _).add
        (integrable_finsetSum S fun ω _ ↦ hQ_dev_int ω))
    have hint_up := integral_mono hH_out hRHS_int hH_casc
    rw [integral_add (f := fun _ ↦ cTail_fn n)
        (g := fun u_out ↦ S.sup' hS E + ∑ ω ∈ S, |Q ω u_out - E ω|) (integrable_const _)
        ((integrable_const _).add (integrable_finsetSum S fun ω _ ↦ hQ_dev_int ω)),
      integral_add (f := fun _ ↦ S.sup' hS E)
        (g := fun u_out ↦ ∑ ω ∈ S, |Q ω u_out - E ω|) (integrable_const _)
        (integrable_finsetSum S fun ω _ ↦ hQ_dev_int ω),
      integral_const, integral_const, integral_finsetSum _ fun ω _ ↦ hQ_dev_int ω] at hint_up
    simp only [probReal_univ, one_smul] at hint_up
    have hE_none : (n : ℝ)⁻¹ * E none = -M := by
      dsimp only [E]; rw [hQ_none, integral_const, probReal_univ, one_smul]
      field_simp [hn_pos.ne']
    have hE_some (j : Fin K) : (n : ℝ)⁻¹ * E (some j) =
        sflRdtSphQuad ((m n : ℝ) / n) d (p_n n) (c_n n) (γ j) (-1) + δ / 4 := by
      have hF_out := integrable_parisiCascadeSeq_quad_out (m := m n) (n := n) hpar (Or.inr rfl)
        (hγ_pos j).ne' (hadm_j j)
      have hquad_eq := sflRdtSphQuad_eq_phi_sq (m := m n) hn hpar (Or.inr rfl)
        (hγ_pos j).ne' (hadm_j j)
      rw [sflRdtPhi_fst_eq hpar
        (fun w ↦ (-1 : ℝ) * (‖sflRdtUVec (p_n n) w‖ ^ 2 / (4 * γ j) + γ j * (n : ℝ)))]
        at hquad_eq
      dsimp only [E]
      rw [show Q (some j) = _ from funext (hQ_some_add j),
        integral_add hF_out (integrable_const _), integral_const, probReal_univ, one_smul,
        mul_add, ← hquad_eq]
      field_simp [hn_pos.ne']
    have hsup_E : (n : ℝ)⁻¹ * S.sup' hS E ≤ L + ε / 2 := by
      obtain ⟨ω₀, _, hsup_eq⟩ := Finset.exists_mem_eq_sup' hS E
      rw [hsup_eq]
      cases ω₀ with
      | none => rw [hE_none]; linarith
      | some j => rw [hE_some j]; exact hq_all j
    have hdev_none : ∫ u_out, |Q none u_out - E none| ∂μm = 0 := by
      dsimp only [E]; rw [hQ_none, integral_const, probReal_univ, one_smul]; simp
    have hdev_some (j : Fin K) :
        (n : ℝ)⁻¹ * ∫ u_out, |Q (some j) u_out - E (some j)| ∂μm <
          ε / (4 * ((K : ℝ) + 1)) := by
      let θj := -1 * (2 * γ j)
      let Ls := parisiThetaLogSum θj (sflRdtInnerB (p_n n)) (sflRdtInnerExp (c_n n))
      let Cs := -1 * γ j * (n : ℝ) + (δ / 4) * (n : ℝ) + (m n : ℝ) * Ls
      have hQ_eq (u_out : Fin (m n) → ℝ) :
          Q (some j) u_out = Cs + coeff_j j n * ∑ i : Fin (m n), u_out i ^ 2 := by
        have hadd := parisiCascadeSeq_add_const _ _ (sflRdtInnerExp_ne_zero hpar)
          (sflRdtQuad_cascade_eval (m := m n) (n := n) hpar (Or.inr rfl)
            (hγ_pos j).ne' (hadm_j j) u_out).1 ((δ / 4) * (n : ℝ))
        have heval := (sflRdtQuad_cascade_eval (m := m n) (n := n) hpar (Or.inr rfl)
          (hγ_pos j).ne' (hadm_j j) u_out).2
        dsimp only [Q]
        rw [hadd, heval, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hcoeff_sum : ∑ i : Fin (m n), (sflRdtB (p_n n) (Fin.last d) * u_out i) ^ 2 /
            (2 * parisiThetaSeq θj (sflRdtInnerB (p_n n)) (sflRdtInnerExp (c_n n))) =
            coeff_j j n * ∑ i : Fin (m n), u_out i ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [coeff_j, θj]; ring
        rw [hcoeff_sum]; dsimp only [Cs, Ls, θj]; ring
      have hE_eq : E (some j) = Cs + coeff_j j n * (m n : ℝ) := by
        dsimp only [E]; simp_rw [hQ_eq]
        rw [integral_add (integrable_const _) ((integrable_finsetSum Finset.univ fun i _ ↦
              integrable_eval_sq_gaussianReal i).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_finsetSum _ fun i _ ↦ integrable_eval_sq_gaussianReal i]
        simp_rw [integral_eval_sq_gaussianReal]
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      have hdiff_eq (u_out : Fin (m n) → ℝ) :
          |Q (some j) u_out - E (some j)| =
            |coeff_j j n| * |∑ i : Fin (m n), (u_out i ^ 2 - 1)| := by
        rw [hQ_eq, hE_eq, show Cs + coeff_j j n * ∑ i : Fin (m n), u_out i ^ 2 -
            (Cs + coeff_j j n * (m n : ℝ)) = coeff_j j n * ∑ i : Fin (m n), (u_out i ^ 2 - 1) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_one]; ring, abs_mul]
      calc (n : ℝ)⁻¹ * ∫ u_out, |Q (some j) u_out - E (some j)| ∂μm
          = (n : ℝ)⁻¹ * (|coeff_j j n| * ∫ u_out, |∑ i : Fin (m n), (u_out i ^ 2 - 1)| ∂μm) := by
            simp_rw [hdiff_eq, integral_const_mul]
        _ ≤ (n : ℝ)⁻¹ * (|coeff_j j n| * √(2 * (m n : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (integral_abs_sum_sq_sub_one_le (m n)) (abs_nonneg _)) (inv_nonneg.mpr hn_pos.le)
        _ = |coeff_j j n| * √(2 * ((m n : ℝ) / n) / (n : ℝ)) := by
            rw [show 2 * ((m n : ℝ) / n) / (n : ℝ) = (2 * (m n : ℝ)) / ((n : ℝ) ^ 2) by
                field_simp [hn_pos.ne'],
              Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
            ring
        _ < ε / (4 * ((K : ℝ) + 1)) := hc_all j
    have hsum_dev : (n : ℝ)⁻¹ * ∑ ω ∈ S, ∫ u_out, |Q ω u_out - E ω| ∂μm < ε / 4 := by
      have hsplit : ∑ ω ∈ S, ∫ u_out, |Q ω u_out - E ω| ∂μm =
          ∫ u_out, |Q none u_out - E none| ∂μm +
            ∑ j : Fin K, ∫ u_out, |Q (some j) u_out - E (some j)| ∂μm := by
        dsimp only [S]; rw [Fintype.sum_option]
      rw [hsplit, hdev_none, zero_add, Finset.mul_sum]
      calc ∑ j : Fin K, (n : ℝ)⁻¹ * ∫ u_out, |Q (some j) u_out - E (some j)| ∂μm
          ≤ (K : ℝ) * (ε / (4 * ((K : ℝ) + 1))) := by
            simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
              Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hdev_some j).le
        _ < ((K : ℝ) + 1) * (ε / (4 * ((K : ℝ) + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one (K : ℝ)) (by positivity)
        _ = ε / 4 := by field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]
    have hphi_up : sflRdtSphPhi d (m n) n (p_n n) (c_n n) (-1) ≤
        (n : ℝ)⁻¹ * cTail_fn n + (n : ℝ)⁻¹ * S.sup' hS E +
          (n : ℝ)⁻¹ * ∑ ω ∈ S, ∫ u_out, |Q ω u_out - E ω| ∂μm := by
      rw [sflRdtSphPhi_apply, sflRdtPhi_fst_eq hpar
        (fun w ↦ (-1 : ℝ) * √(n : ℝ) * ‖sflRdtUVec (p_n n) w‖)]
      calc (n : ℝ)⁻¹ * ∫ u_out, parisiCascadeSeq μd (sflRdtInnerExp (c_n n)) (H u_out) ∂μm
          ≤ (n : ℝ)⁻¹ * (cTail_fn n + (S.sup' hS E + ∑ ω ∈ S, ∫ u_out, |Q ω u_out - E ω| ∂μm)) :=
            mul_le_mul_of_nonneg_left hint_up (inv_nonneg.mpr hn_pos.le)
        _ = _ := by ring
    rw [abs_lt]; constructor <;> linarith
  simpa only [Real.dist_eq] using Filter.eventually_atTop.mp hev

/-- **Unconditional general-`d` spherical Parisi saddle convergence**: for any lifting depth
`d : ℕ`, `s ∈ {1, -1}`, convergent ratios `m n / n → α > 0`, and admissible sequences
`(p_n, c_n) → (pHat, cHat)` at a radial stationary point `γSq > 0` (`HasDerivAt ... 0 γSq`
and `ParisiThetaAdmissible`), `sflRdtSphPhi d (m n) n (p_n n) (c_n n) s` converges unconditionally
to `sflRdtSphQuad α d pHat cHat γSq s` under standard Lean axioms. -/
theorem tendsto_sflRdtSphPhi_of_tendsto {d : ℕ} {m : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α))
    {pHat cHat : Fin (d + 2) → ℝ}
    (hpHat : pHat 0 = 1 ∧ pHat (Fin.last (d + 1)) = 0 ∧ Antitone pHat)
    (hcHat : IsSflRdtCParams d cHat) {γSq s : ℝ} (hγ : 0 < γSq) (hs : s = 1 ∨ s = -1)
    (hadm : ParisiThetaAdmissible (s * (2 * γSq)) (sflRdtInnerB pHat) (sflRdtInnerExp cHat))
    (hderiv : HasDerivAt (fun γ ↦ sflRdtSphQuad α d pHat cHat γ s) 0 γSq)
    {p_n c_n : ℕ → Fin (d + 2) → ℝ}
    (hp_n : ∀ᶠ n in atTop, p_n n 0 = 1 ∧ p_n n (Fin.last (d + 1)) = 0 ∧ Antitone (p_n n))
    (hc_n : ∀ᶠ n in atTop, IsSflRdtCParams d (c_n n))
    (hp : Tendsto p_n atTop (𝓝 pHat)) (hc : Tendsto c_n atTop (𝓝 cHat)) :
    Tendsto (fun n ↦ sflRdtSphPhi d (m n) n (p_n n) (c_n n) s) atTop
      (𝓝 (sflRdtSphQuad α d pHat cHat γSq s)) := by
  rcases hs with rfl | rfl
  · exact tendsto_sflRdtSphPhi_of_tendsto_pos hα hm hpHat hcHat hγ
      (by simpa only [one_mul] using hadm) hderiv hp_n hc_n hp hc
  · exact tendsto_sflRdtSphPhi_of_tendsto_neg hα hm hpHat hcHat hγ hderiv hp_n hc_n hp hc

/-- Constant-parameter specialization of `tendsto_sflRdtSphPhi_of_tendsto`. -/
theorem tendsto_sflRdtSphPhi_const {d : ℕ} {m : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α))
    {p c : Fin (d + 2) → ℝ}
    (hp : p 0 = 1 ∧ p (Fin.last (d + 1)) = 0 ∧ Antitone p) (hc : IsSflRdtCParams d c)
    {γSq s : ℝ} (hγ : 0 < γSq) (hs : s = 1 ∨ s = -1)
    (hadm : ParisiThetaAdmissible (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c))
    (hderiv : HasDerivAt (fun γ ↦ sflRdtSphQuad α d p c γ s) 0 γSq) :
    Tendsto (fun n ↦ sflRdtSphPhi d (m n) n p c s) atTop
      (𝓝 (sflRdtSphQuad α d p c γSq s)) :=
  tendsto_sflRdtSphPhi_of_tendsto hα hm hp hc hγ hs hadm hderiv
    (Eventually.of_forall fun _ ↦ hp) (Eventually.of_forall fun _ ↦ hc)
    tendsto_const_nhds tendsto_const_nhds

end SaddleConvergence

end ProbabilityTheory

