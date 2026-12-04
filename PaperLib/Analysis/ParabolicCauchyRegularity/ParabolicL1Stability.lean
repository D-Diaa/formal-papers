module

public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicBernstein
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Forward `L¹₁`-Gradient Bound and Two-Curve `L¹₁` Stability

This module completes the `ε`-independent and `L_y`-independent `L¹₁` parabolic stability theory
for classical rapidly decaying forward solutions `DecayingForwardSolution`.

## Main declarations

All declarations live in `PaperLib.Analysis.ParabolicCauchyRegularity`:

* `DecayingForwardSolution.sum_integral_japaneseBracket_abs_partialDeriv_le`:
  `ε`-independent and `L_y`-independent forward `L¹₁`-gradient estimate
  `∑_k ∫ ⟨x⟩ |∂_k u(t, x)| ≤ (C_grad / √(t - t₀)) ∫ ⟨x⟩ |g(x)|`
  with `C_grad = l1GradConst d lam Lam C_A (t₁ - t₀)`, proved by forward–backward duality against
  `BracketBackwardSolution.abs_partialDeriv_psi_le` and a weighted maximum-principle Volterra
  closure.
* `DecayingForwardSolution.integral_japaneseBracket_abs_sub_two_curves_le`:
  `ε`-independent and `L_y`-independent two-curve `L¹₁` stability estimate
  `∫ ⟨x⟩ |u₁(t, x) - u₂(t, x)| ≤ e^{C₀ (t - t₀)} ∫ ⟨x⟩ |g₁ - g₂| + C_stab Δ ∫ ⟨x⟩ |g₂|`
  under uniform diffusion difference `|A_{y₁, ε₁} - A_{y₂, ε₂}| ≤ Δ`.
-/

open scoped Topology NNReal ContDiff
open MeasureTheory Filter Set TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime
  TauCeti.ParabolicC2HolderSpace
open PaperLib.Analysis.SpecialFunctions PaperLib.PDE

namespace PaperLib.Analysis.ParabolicCauchyRegularity

public section

/-! ### 1. Forward `L¹₁`-gradient bound via backward Bernstein duality -/

section ForwardL1Gradient

private lemma continuous_partialDeriv_of_contDiff {d : ℕ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (i : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f) :
    Continuous (partialDeriv i f) := by
  have hfn : partialDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) :=
    funext fun x ↦ partialDeriv_apply i f x
  rw [hfn]; exact (hf.continuous_fderiv hn).clm_apply continuous_const

private lemma continuous_psit {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (bsol : BracketBackwardSolution A y hε ht F) (s : ℝ) : Continuous (bsol.psit s) := by
  have heq : bsol.psit s = fun x ↦ japaneseBracket x *
      timeDerivL bsol.v (slabMk x (projIcc t₀ t₁ ht.le s)) :=
    funext fun x ↦ bsol.psit_apply s x
  rw [heq]; exact continuous_japaneseBracket.mul
    ((timeDerivL bsol.v).continuous.comp
      (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))

private lemma bracket_mul_decay {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    japaneseBracket x ^ (-((d : ℝ) + 3)) * japaneseBracket x =
      japaneseBracket x ^ (-((d : ℝ) + 2)) := by
  conv_lhs => arg 2; rw [← Real.rpow_one (japaneseBracket x)]
  rw [← Real.rpow_add (japaneseBracket_pos x)]; congr 1; ring

private lemma norm_mul_le_of_decay_growth {d : ℕ} {a b C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    {x : EuclideanSpace ℝ (Fin d)} (ha : |a| ≤ C₁ * japaneseBracket x ^ (-((d : ℝ) + 3)))
    (hb : |b| ≤ C₂ * japaneseBracket x) :
    ‖a * b‖ ≤ C₁ * C₂ * japaneseBracket x ^ (-((d : ℝ) + 2)) := by
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := mul_le_mul ha hb (abs_nonneg _)
    (mul_nonneg hC₁ (Real.rpow_nonneg (japaneseBracket_nonneg x) _))
  have h2 : C₁ * japaneseBracket x ^ (-((d : ℝ) + 3)) * (C₂ * japaneseBracket x) =
      C₁ * C₂ * japaneseBracket x ^ (-((d : ℝ) + 2)) := by
    rw [← bracket_mul_decay x]; ring
  linarith

/-- Double integration by parts `∫ (∂_k ψ)(∂_i F) = ∫ (∂_i ψ)(∂_k F)` for `C²`
`O(⟨x⟩)`-growing `ψ` and `C²` `O(⟨x⟩^{-(d+3)})`-decaying `F`. -/
private lemma integral_partialDeriv_psi_mul_div_eq {d : ℕ} (k i : Fin d)
    {ψ F : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hF : ContDiff ℝ 2 F)
    {Cψ CF : ℝ} (hCF : 0 ≤ CF)
    (hbψ : ∀ x, |ψ x| ≤ Cψ * japaneseBracket x ∧
      ∀ a, |partialDeriv a ψ x| ≤ Cψ * japaneseBracket x)
    (hbF : ∀ x, |F x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a, |partialDeriv a F x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      ∀ a b, |partialDeriv a (partialDeriv b F) x| ≤
        CF * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    ∫ x, partialDeriv k ψ x * partialDeriv i F x =
      ∫ x, partialDeriv i ψ x * partialDeriv k F x := by
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      CF * Cψ * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul (CF * Cψ)
  have hpd_d : ∀ a x, DifferentiableAt ℝ (partialDeriv a F) x := fun a x ↦ by
    have hfn : partialDeriv a F = fun w ↦ fderiv ℝ F w (EuclideanSpace.single a 1) :=
      funext fun w ↦ partialDeriv_apply a F w
    rw [hfn]; exact (((hF.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).differentiable one_ne_zero x)
  have hpd2_c : ∀ a b, Continuous (partialDeriv a (partialDeriv b F)) := fun a b ↦ by
    have hfn : partialDeriv a (partialDeriv b F) = fun x ↦
        fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) :=
      funext fun x ↦ partialDeriv_eq_fderiv_fderiv hF a b x
    rw [hfn]; exact ((((hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).clm_apply continuous_const)
  have hstep1 : ∫ x, partialDeriv k ψ x * partialDeriv i F x =
      -∫ x, ψ x * partialDeriv k (partialDeriv i F) x := by
    have h1 := integral_mul_partialDeriv_eq_neg k (f := partialDeriv i F) (g := ψ)
      (hdom.mono' ((hpd2_c k i).mul hψ.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦
          norm_mul_le_of_decay_growth hCF ((hbF x).2.2 k i) (hbψ x).1))
      (hdom.mono' ((continuous_partialDeriv_of_contDiff (by simp) i hF).mul
        (continuous_partialDeriv_of_contDiff (by simp) k hψ)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦
          norm_mul_le_of_decay_growth hCF ((hbF x).2.1 i) ((hbψ x).2 k)))
      (hdom.mono' ((continuous_partialDeriv_of_contDiff (by simp) i hF).mul
        hψ.continuous).aestronglyMeasurable (Eventually.of_forall fun x ↦
          norm_mul_le_of_decay_growth hCF ((hbF x).2.1 i) (hbψ x).1))
      (hpd_d i) (fun x ↦ hψ.differentiable (by simp) x)
    have hl : (fun x ↦ partialDeriv k ψ x * partialDeriv i F x) =
        fun x ↦ partialDeriv i F x * partialDeriv k ψ x := funext fun x ↦ mul_comm _ _
    have hr : (fun x ↦ ψ x * partialDeriv k (partialDeriv i F) x) =
        fun x ↦ partialDeriv k (partialDeriv i F) x * ψ x := funext fun x ↦ mul_comm _ _
    rw [hl, hr, h1]
  have hstep2 : ∫ x, ψ x * partialDeriv k (partialDeriv i F) x =
      ∫ x, ψ x * partialDeriv i (partialDeriv k F) x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [partialDeriv_comm hF k i x]
  have hstep3 : ∫ x, ψ x * partialDeriv i (partialDeriv k F) x =
      -∫ x, partialDeriv i ψ x * partialDeriv k F x :=
    integral_mul_partialDeriv_eq_neg i (f := ψ) (g := partialDeriv k F)
      (hdom.mono' ((continuous_partialDeriv_of_contDiff (by simp) i hψ).mul
        (continuous_partialDeriv_of_contDiff (by simp) k hF)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [mul_comm]; exact norm_mul_le_of_decay_growth hCF ((hbF x).2.1 k) ((hbψ x).2 i)))
      (hdom.mono' (hψ.continuous.mul (hpd2_c i k)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [mul_comm]; exact norm_mul_le_of_decay_growth hCF ((hbF x).2.2 i k) (hbψ x).1))
      (hdom.mono' (hψ.continuous.mul
        (continuous_partialDeriv_of_contDiff (by simp) k hF)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [mul_comm]; exact norm_mul_le_of_decay_growth hCF ((hbF x).2.1 k) (hbψ x).1))
      (fun x ↦ hψ.differentiable (by simp) x) (hpd_d k)
  rw [hstep1, hstep2, hstep3, neg_neg]

/-- Integration by parts
`∫ w(x) * ∂_t ψ(s, x) = ∑ i j, ∫ ∂_i ψ(s, x) * a_{ij}(s, x) * ∂_j w(x)` for any `C²`
function `w` with `O(⟨x⟩^{-(d+3)})` decay on `w` and `∇w`. -/
private lemma integral_mul_psit_eq_sum_grad {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t' : ℝ} {ht' : t₀ < t'}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (bsol : BracketBackwardSolution A y hε ht' F)
    {s : ℝ} (hs_icc' : s ∈ Icc t₀ t') (hys : y s ∈ K)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_cd : ContDiff ℝ 2 w)
    {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hbw : ∀ x, |w x| ≤ Cw * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      ∀ j, |partialDeriv j w x| ≤ Cw * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    ∫ x, w x * bsol.psit s x =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
        mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x * partialDeriv j w x := by
  have hLam0 : 0 ≤ Lam := (lt_of_lt_of_le hB.lam_pos hB.lam_le_Lam).le
  obtain ⟨Cp, hCp, hbp⟩ := bsol.exists_growth_bound
  let Fp : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
    ∑ i : Fin d,
      mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i x * partialDeriv i (bsol.psi s) x
  have hA_cd : ∀ i j,
      ContDiff ℝ ∞ (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) := fun i j ↦
    hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) hys i j
  have hA_bd : ∀ i j x,
      |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x| ≤ Lam := fun i j x ↦
    hB.mollifyDiffusionEntry_abs_le (mollifierBump d hε) hys i j x
  have hdA_bd : ∀ i j a x,
      |partialDeriv a (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x| ≤ C_A :=
    fun i j a x ↦ by
      rw [partialDeriv_apply]
      simpa using hB.mollifyDiffusionEntry_abs_fderiv_le (mollifierBump d hε) hys i j x
        (EuclideanSpace.single a 1)
  have hpd_psi_c : ∀ i, Continuous (partialDeriv i (bsol.psi s)) := fun i ↦
    continuous_partialDeriv_of_contDiff (by simp) i (bsol.contDiff_psi s)
  have hpd_psi_d : ∀ i x, DifferentiableAt ℝ (partialDeriv i (bsol.psi s)) x := fun i x ↦ by
    have hfn : partialDeriv i (bsol.psi s) =
        fun z ↦ fderiv ℝ (bsol.psi s) z (EuclideanSpace.single i 1) :=
      funext fun z ↦ partialDeriv_apply i _ z
    rw [hfn]; exact ((((bsol.contDiff_psi s).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).differentiable one_ne_zero x)
  have hpd2_psi_c : ∀ a b, Continuous (partialDeriv a (partialDeriv b (bsol.psi s))) :=
    fun a b ↦ by
      have hfn : partialDeriv a (partialDeriv b (bsol.psi s)) = fun x ↦
          fderiv ℝ (fderiv ℝ (bsol.psi s)) x (EuclideanSpace.single a 1)
            (EuclideanSpace.single b 1) :=
        funext fun x ↦ partialDeriv_eq_fderiv_fderiv (bsol.contDiff_psi s) a b x
      rw [hfn]
      exact (((((bsol.contDiff_psi s).fderiv_right (m := 1) (by norm_num)).continuous_fderiv
        one_ne_zero).clm_apply continuous_const).clm_apply continuous_const)
  have hpdw_c : ∀ j, Continuous (partialDeriv j w) := fun j ↦
    continuous_partialDeriv_of_contDiff (by simp) j hw_cd
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Cw * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul (Cw * Cp)
  have hdomA : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((d : ℝ) * (Lam + C_A) * Cw * Cp) * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul _
  have hboundB : ∀ {a b : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      |a| ≤ Cw * japaneseBracket x ^ (-((d : ℝ) + 3)) →
      |b| ≤ (d : ℝ) * (Lam + C_A) * Cp * japaneseBracket x →
      ‖a * b‖ ≤
        ((d : ℝ) * (Lam + C_A) * Cw * Cp) * japaneseBracket x ^ (-((d : ℝ) + 2)) :=
    fun {a b x} ha hb ↦ by
      have h := norm_mul_le_of_decay_growth hCw ha hb
      have heq : Cw * ((d : ℝ) * (Lam + C_A) * Cp) = (d : ℝ) * (Lam + C_A) * Cw * Cp := by ring
      rwa [heq] at h
  have hFp_cont : ∀ j, Continuous (Fp j) := fun j ↦
    continuous_finsetSum _ fun i _ ↦ (hA_cd j i).continuous.mul (hpd_psi_c i)
  have hFp_diff : ∀ j x, DifferentiableAt ℝ (Fp j) x := fun j x ↦
    DifferentiableAt.fun_sum fun i _ ↦
      ((hA_cd j i).differentiable (by simp) x).mul (hpd_psi_d i x)
  have hFp_bd : ∀ j x, |Fp j x| ≤ (d : ℝ) * Lam * Cp * japaneseBracket x := fun j x ↦ by
    calc |Fp j x|
        ≤ ∑ i : Fin d,
            |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i x *
              partialDeriv i (bsol.psi s) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, Lam * (Cp * japaneseBracket x) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hA_bd j i x) ((hbp s hs_icc' x).2.2.1 i) (abs_nonneg _) hLam0
      _ = (d : ℝ) * Lam * Cp * japaneseBracket x := by simp [Finset.sum_const]; ring
  have hdFp_eq : ∀ j x, partialDeriv j (Fp j) x =
      ∑ i : Fin d,
        (partialDeriv j (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i) x *
            partialDeriv i (bsol.psi s) x +
          mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i x *
            partialDeriv j (partialDeriv i (bsol.psi s)) x) := fun j x ↦ by
    rw [partialDeriv_sum Finset.univ j
      (f := fun i z ↦ mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i z *
        partialDeriv i (bsol.psi s) z)
      fun i _ ↦ ((hA_cd j i).differentiable (by simp) x).mul (hpd_psi_d i x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_mul j ((hA_cd j i).differentiable (by simp) x) (hpd_psi_d i x)]; ring
  have hdFp_cont : ∀ j, Continuous (partialDeriv j (Fp j)) := fun j ↦ by
    rw [funext (hdFp_eq j)]; exact continuous_finsetSum _ fun i _ ↦
      ((continuous_partialDeriv_of_contDiff (by simp) j (hA_cd j i)).mul (hpd_psi_c i)).add
        ((hA_cd j i).continuous.mul (hpd2_psi_c j i))
  have hdFp_bd : ∀ j x, |partialDeriv j (Fp j) x| ≤ (d : ℝ) * (Lam + C_A) * Cp *
      japaneseBracket x := fun j x ↦ by
    rw [hdFp_eq j x]
    calc _ ≤ ∑ i : Fin d,
              |partialDeriv j (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i) x *
                partialDeriv i (bsol.psi s) x +
              mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i x *
                partialDeriv j (partialDeriv i (bsol.psi s)) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (Lam + C_A) * (Cp * japaneseBracket x) :=
          Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans <| by
            rw [abs_mul, abs_mul]
            have h1 := mul_le_mul (hdA_bd j i j x) ((hbp s hs_icc' x).2.2.1 i)
              (abs_nonneg _) hB.C_A_nonneg
            have h2 := mul_le_mul (hA_bd j i x) ((hbp s hs_icc' x).2.2.2 j i) (abs_nonneg _) hLam0
            linarith
      _ = (d : ℝ) * (Lam + C_A) * Cp * japaneseBracket x := by simp [Finset.sum_const]; ring
  have hint_main : ∀ i j, Integrable (fun x ↦ partialDeriv i (bsol.psi s) x *
      mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
      partialDeriv j w x) volume := fun i j ↦
    (hdom.const_mul Lam).mono'
      (((hpd_psi_c i).mul (hA_cd i j).continuous).mul (hpdw_c j)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 := mul_le_mul ((hbp s hs_icc' x).2.2.1 i) (hA_bd i j x) (abs_nonneg _)
          (mul_nonneg hCp (japaneseBracket_nonneg x))
        have h2 := mul_le_mul h1 ((hbw x).2 j) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hCp (japaneseBracket_nonneg x)) hLam0)
        have h3 : Cp * japaneseBracket x * Lam * (Cw * japaneseBracket x ^ (-((d : ℝ) + 3))) =
            Lam * (Cw * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) := by
          rw [← bracket_mul_decay x]; ring
        linarith)
  have hfn : (fun x ↦ w x * bsol.psit s x) =
      fun x ↦ -(∑ j : Fin d, w x * partialDeriv j (Fp j) x) :=
    funext fun x ↦ by rw [bsol.psit_eq_neg_div hB hs_icc' hys x, mul_neg, Finset.mul_sum]
  have hLam_le : Lam ≤ Lam + C_A := le_add_of_nonneg_right hB.C_A_nonneg
  rw [hfn, integral_neg, integral_finsetSum]
  · have hibp_sum : -(∑ j : Fin d, ∫ x, w x * partialDeriv j (Fp j) x) =
        ∑ j : Fin d, ∫ x, partialDeriv j w x * Fp j x := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := integral_mul_partialDeriv_eq_neg j (f := w) (g := Fp j)
        (hdomA.mono' ((hpdw_c j).mul (hFp_cont j)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ hboundB ((hbw x).2 j)
            ((hFp_bd j x).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLam_le
                (Nat.cast_nonneg d)) hCp) (japaneseBracket_nonneg x)))))
        (hdomA.mono' (hw_cd.continuous.mul (hdFp_cont j)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ hboundB (hbw x).1 (hdFp_bd j x)))
        (hdomA.mono' (hw_cd.continuous.mul (hFp_cont j)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ hboundB (hbw x).1
            ((hFp_bd j x).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLam_le
                (Nat.cast_nonneg d)) hCp) (japaneseBracket_nonneg x)))))
        (fun x ↦ hw_cd.differentiable (by simp) x) (hFp_diff j)
      linarith
    rw [hibp_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfn2 : (fun x ↦ partialDeriv j w x * Fp j x) =
        fun x ↦ ∑ i : Fin d, partialDeriv i (bsol.psi s) x *
          mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
          partialDeriv j w x := funext fun x ↦ by
      simp only [Fp, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsymm : mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i x =
          mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x := by
        have hM := congrFun (congrFun
          (hB.mollifyDiffusion_isSymm (mollifierBump d hε) hys x) i) j
        simpa [Matrix.transpose_apply, mollifyDiffusion_apply] using hM
      rw [hsymm]; ring
    rw [hfn2, integral_finsetSum _ fun i _ ↦ hint_main i j]
  · intro j _
    exact hdomA.mono' (hw_cd.continuous.mul (hdFp_cont j)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hboundB (hbw x).1 (hdFp_bd j x))

/-- Auxiliary pairing identity for `∂_k u` against a bracket-growing backward solution `bsol`:
the principal divergence terms cancel, leaving only the `∂_k A_ε` commutator. -/
private lemma partialDeriv_backward_pairing_eq {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g)
    {t' : ℝ} (ht' : t₀ < t') (ht'le : t' ≤ t₁)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (bsol : BracketBackwardSolution A y hε ht' F)
    (k : Fin d) {s : ℝ} (hs : s ∈ Ioo t₀ t') :
    (∫ x, sol.dkt k s x * bsol.psi s x) +
        (∫ x, partialDeriv k (sol.u s) x * bsol.psit s x) =
      -∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
        partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
        partialDeriv j (sol.u s) x := by
  have hs_icc' : s ∈ Icc t₀ t' := Ioo_subset_Icc_self hs
  have hs_icc : s ∈ Icc t₀ t₁ := ⟨hs_icc'.1, hs_icc'.2.trans ht'le⟩
  have hs_oo : s ∈ Ioo t₀ t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht'le⟩
  have hys : y s ∈ K := hyK s hs_icc
  have hLam0 : 0 ≤ Lam := (lt_of_lt_of_le hB.lam_pos hB.lam_le_Lam).le
  obtain ⟨Cu, hCu, hbu⟩ := sol.exists_decay_bound
  obtain ⟨Cp, hCp, hbp⟩ := bsol.exists_growth_bound
  let Fu : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    ∑ j : Fin d,
      mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x * partialDeriv j (sol.u s) x
  have hFu_prop := fun i ↦ flux_contDiff_and_decay hB sol hs_icc hys i
  have hA_cd : ∀ i j,
      ContDiff ℝ ∞ (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) := fun i j ↦
    hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) hys i j
  have hA_bd : ∀ i j x,
      |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x| ≤ Lam := fun i j x ↦
    hB.mollifyDiffusionEntry_abs_le (mollifierBump d hε) hys i j x
  have hdA_bd : ∀ i j a x,
      |partialDeriv a (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x| ≤ C_A :=
    fun i j a x ↦ by
      rw [partialDeriv_apply]
      simpa using hB.mollifyDiffusionEntry_abs_fderiv_le (mollifierBump d hε) hys i j x
        (EuclideanSpace.single a 1)
  have hpd_psi_c : ∀ i, Continuous (partialDeriv i (bsol.psi s)) := fun i ↦
    continuous_partialDeriv_of_contDiff (by simp) i (bsol.contDiff_psi s)
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul (Cu * Cp)
  have hdFu_expand : ∀ i x, partialDeriv k (Fu i) x =
      ∑ j : Fin d,
        (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
            partialDeriv j (partialDeriv k (sol.u s)) x +
          partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
            partialDeriv j (sol.u s) x) := fun i x ↦ by
    rw [partialDeriv_sum Finset.univ k
      (f := fun j w ↦ mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j w *
        partialDeriv j (sol.u s) w)
      fun j _ ↦ ((hA_cd i j).differentiable (by simp) x).mul
        ((sol.contDiff_partialDeriv_u j s).differentiable (by simp) x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv_mul k ((hA_cd i j).differentiable (by simp) x)
      ((sol.contDiff_partialDeriv_u j s).differentiable (by simp) x),
      partialDeriv_comm (sol.contDiff_u s) k j x]
  have hint_main : ∀ i j, Integrable (fun x ↦ partialDeriv i (bsol.psi s) x *
      mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
      partialDeriv j (partialDeriv k (sol.u s)) x) volume := fun i j ↦
    (hdom.const_mul Lam).mono'
      (((hpd_psi_c i).mul (hA_cd i j).continuous).mul
        (continuous_partialDeriv_partialDeriv_u sol j k s)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 := mul_le_mul ((hbp s hs_icc' x).2.2.1 i) (hA_bd i j x) (abs_nonneg _)
          (mul_nonneg hCp (japaneseBracket_nonneg x))
        have h2 := mul_le_mul h1 ((hbu s hs_icc x).2.2.2.2.1 j k) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hCp (japaneseBracket_nonneg x)) hLam0)
        have h3 : Cp * japaneseBracket x * Lam * (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) =
            Lam * (Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) := by
          rw [← bracket_mul_decay x]; ring
        linarith)
  have hint_comm : ∀ i j, Integrable (fun x ↦ partialDeriv i (bsol.psi s) x *
      partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
      partialDeriv j (sol.u s) x) volume := fun i j ↦
    (hdom.const_mul C_A).mono'
      (((hpd_psi_c i).mul (continuous_partialDeriv_of_contDiff (by simp) k (hA_cd i j))).mul
        (sol.contDiff_partialDeriv_u j s).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 := mul_le_mul ((hbp s hs_icc' x).2.2.1 i) (hdA_bd i j k x) (abs_nonneg _)
          (mul_nonneg hCp (japaneseBracket_nonneg x))
        have h2 := mul_le_mul h1 ((hbu s hs_icc x).2.2.1 j) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hCp (japaneseBracket_nonneg x)) hB.C_A_nonneg)
        have h3 : Cp * japaneseBracket x * C_A * (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) =
            C_A * (Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) := by
          rw [← bracket_mul_decay x]; ring
        linarith)
  have hterm1 : ∫ x, sol.dkt k s x * bsol.psi s x =
      -(∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
          mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
          partialDeriv j (partialDeriv k (sol.u s)) x) -
      (∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
          partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
          partialDeriv j (sol.u s) x) := by
    have hcomm_l : (fun x ↦ sol.dkt k s x * bsol.psi s x) =
        fun x ↦ bsol.psi s x * sol.dkt k s x := funext fun x ↦ mul_comm _ _
    rw [hcomm_l, sol.integral_mul_dkt_eq_neg k ((bsol.contDiff_psi s).of_le (by simp)) hCp
      (fun x ↦ (hbp s hs_icc' x).1) (fun x ↦ (hbp s hs_icc' x).2.2.1 k) hs_oo]
    have hdiv_fn : (fun x ↦ partialDeriv k (bsol.psi s) x * sol.ut s x) =
        fun x ↦ ∑ i : Fin d, partialDeriv k (bsol.psi s) x * partialDeriv i (Fu i) x :=
      funext fun x ↦ by rw [sol.ut_eq_div hB hs_icc hys x, Finset.mul_sum]
    rw [hdiv_fn, integral_finsetSum]
    · have hsum_ibp :
          ∑ i : Fin d, ∫ x, partialDeriv k (bsol.psi s) x * partialDeriv i (Fu i) x =
          ∑ i : Fin d, ∫ x, partialDeriv i (bsol.psi s) x * partialDeriv k (Fu i) x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        obtain ⟨hF_cd, CF, hCF, hbF⟩ := hFu_prop i
        exact integral_partialDeriv_psi_mul_div_eq k i (bsol.contDiff_psi s) hF_cd hCF
          (fun x ↦ ⟨(hbp s hs_icc' x).1, (hbp s hs_icc' x).2.2.1⟩) hbF
      rw [hsum_ibp]
      have hsplit : ∑ i : Fin d, ∫ x, partialDeriv i (bsol.psi s) x * partialDeriv k (Fu i) x =
          (∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
            mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
            partialDeriv j (partialDeriv k (sol.u s)) x) +
          (∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
            partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
            partialDeriv j (sol.u s) x) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfn : (fun x ↦ partialDeriv i (bsol.psi s) x * partialDeriv k (Fu i) x) =
            fun x ↦ ∑ j : Fin d,
              (partialDeriv i (bsol.psi s) x *
                  mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
                  partialDeriv j (partialDeriv k (sol.u s)) x +
                partialDeriv i (bsol.psi s) x *
                  partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
                  partialDeriv j (sol.u s) x) := funext fun x ↦ by
          rw [hdFu_expand i x, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfn, integral_finsetSum]
        · rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ integral_add (hint_main i j) (hint_comm i j)
        · exact fun j _ ↦ (hint_main i j).add (hint_comm i j)
      rw [hsplit]; ring
    · intro i _
      obtain ⟨hF_cd, CF, hCF, hbF⟩ := hFu_prop i
      exact ((integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul
        (CF * Cp)).mono'
        ((hpd_psi_c k).mul (continuous_partialDeriv_of_contDiff (by simp) i hF_cd)
          ).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [mul_comm]
          exact norm_mul_le_of_decay_growth hCF ((hbF x).2.1 i) ((hbp s hs_icc' x).2.2.1 k))
  have hterm2 := integral_mul_psit_eq_sum_grad hB bsol hs_icc' hys
    (sol.contDiff_partialDeriv_u k s) hCu
    (fun x ↦ ⟨(hbu s hs_icc x).2.2.1 k, fun j ↦ (hbu s hs_icc x).2.2.2.2.1 j k⟩)
  rw [hterm1, hterm2]; ring

/-- `ε`-independent and `L_y`-independent forward `L¹₁`-gradient bound:
`∑_k ∫ ⟨x⟩ |∂_k u(t, x)| ≤ (C_grad / √(t - t₀)) ∫ ⟨x⟩ |g(x)|` with
`C_grad = l1GradConst d lam Lam C_A (t₁ - t₀)`. -/
theorem DecayingForwardSolution.sum_integral_japaneseBracket_abs_partialDeriv_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    {ε : ℝ} {hε : 0 < ε} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g)
    {t : ℝ} (htmem : t ∈ Ioc t₀ t₁) :
    ∑ k : Fin d, ∫ x, japaneseBracket x * |partialDeriv k (sol.u t) x| ≤
      (l1GradConst d lam Lam C_A (t₁ - t₀) / Real.sqrt (t - t₀)) *
        ∫ x, japaneseBracket x * |g x| := by
  set T : ℝ := t₁ - t₀
  have hLam0 : 0 ≤ Lam := (lt_of_lt_of_le hB.lam_pos hB.lam_le_Lam).le
  set C_B : ℝ := bernsteinConst d lam Lam C_A T
  have hCB : 0 ≤ C_B := bernsteinConst_nonneg d lam Lam C_A T
  set M : ℝ := l1GradExponent d lam Lam C_A T
  have hM_root : 0 < 16 * (d : ℝ) ^ 2 * C_A * C_B + 1 := by have := hB.C_A_nonneg; positivity
  have hM : 0 < M := by
    rw [show M = l1GradExponent d lam Lam C_A T from rfl, l1GradExponent_apply]
    exact sq_pos_of_pos hM_root
  set M_g : ℝ := ∫ x, japaneseBracket x * |g x|
  have hMg : 0 ≤ M_g :=
    integral_nonneg fun x ↦ mul_nonneg (japaneseBracket_nonneg x) (abs_nonneg _)
  obtain ⟨Cu, hCu, hbu⟩ := sol.exists_decay_bound
  have hdom_u : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Cu * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul Cu
  let N : ℝ → ℝ :=
    fun s ↦ ∑ k : Fin d, ∫ x, japaneseBracket x * |partialDeriv k (sol.u s) x|
  have hN_nn : ∀ s, 0 ≤ N s := fun s ↦ Finset.sum_nonneg fun k _ ↦
    integral_nonneg fun x ↦ mul_nonneg (japaneseBracket_nonneg x) (abs_nonneg _)
  have hN_cont : ContinuousOn N (Icc t₀ t₁) := continuousOn_finsetSum _ fun k _ ↦
    continuousOn_of_dominated
      (fun s _ ↦ (continuous_japaneseBracket.mul
        (sol.contDiff_partialDeriv_u k s).continuous.abs).aestronglyMeasurable)
      (fun s hs ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x), abs_abs]
        have h1 := mul_le_mul_of_nonneg_left ((hbu s hs x).2.2.1 k) (japaneseBracket_nonneg x)
        have h2 : japaneseBracket x * (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) =
            Cu * japaneseBracket x ^ (-((d : ℝ) + 2)) := by
          rw [← bracket_mul_decay x]; ring
        linarith)
      hdom_u
      (Eventually.of_forall fun x ↦
        (continuous_const.mul ((sol.continuous_time_fields x).2.2.1 k).abs).continuousOn)
  have hN_bound : ∃ B_N ≥ 0, ∀ s ∈ Icc t₀ t₁, N s ≤ B_N := by
    obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hN_cont
    exact ⟨N s_max, hN_nn s_max, fun s hs ↦ hs_max hs⟩
  have hNdiv_int_all : ∀ t' ∈ Ioc t₀ t₁,
      IntervalIntegrable (fun s ↦ N s / Real.sqrt (t' - s)) volume t₀ t' := fun t' ht'mem ↦ by
    obtain ⟨B_N, hBN, hNle⟩ := hN_bound
    have hmeas : AEStronglyMeasurable (fun s ↦ N s / Real.sqrt (t' - s))
        (volume.restrict (Ioc t₀ t')) :=
      (((hN_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht'mem.2))
        ).aestronglyMeasurable measurableSet_Ioc).mul
        ((continuous_const.sub continuous_id).sqrt.measurable.inv.aestronglyMeasurable)).congr
        (Eventually.of_forall fun s ↦ (div_eq_mul_inv _ _).symm)
    have hdom_t : IntegrableOn (fun s ↦ B_N * (Real.sqrt (t' - s))⁻¹) (Ioc t₀ t') volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht'mem.1.le).mp
        (intervalIntegrable_inv_sqrt_sub_right ht'mem.1.le)).const_mul B_N
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht'mem.1.le]
    refine hdom_t.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hN_nn s), abs_of_nonneg (Real.sqrt_nonneg _),
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hNle s ⟨hs.1.le, hs.2.trans ht'mem.2⟩)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hvol : ∀ t' ∈ Ioc t₀ t₁, N t' ≤ ((d : ℝ) * C_B / Real.sqrt (t' - t₀)) * M_g +
      ((d : ℝ) ^ 2 * C_A * C_B) * ∫ s in t₀..t', N s / Real.sqrt (t' - s) :=
    fun t' ht'mem ↦ by
    have ht' : t₀ < t' := ht'mem.1
    have ht'le : t' ≤ t₁ := ht'mem.2
    have hT'le : t' - t₀ ≤ T := by dsimp only [T]; linarith
    have hCB_le : bernsteinConst d lam Lam C_A (t' - t₀) ≤ C_B :=
      bernsteinConst_mono hB.lam_pos hLam0 hB.C_A_nonneg (sub_nonneg.mpr ht'.le) hT'le
    have hyK' : ∀ s ∈ Icc t₀ t', y s ∈ K := fun s hs ↦ hyK s ⟨hs.1, hs.2.trans ht'le⟩
    have hyLip' : ∀ s ∈ Icc t₀ t', ∀ r ∈ Icc t₀ t', ‖y s - y r‖ ≤ L_y * |s - r| :=
      fun s hs r hr ↦ hyLip s ⟨hs.1, hs.2.trans ht'le⟩ r ⟨hr.1, hr.2.trans ht'le⟩
    have hNdiv_int := hNdiv_int_all t' ht'mem
    have hper_k : ∀ k : Fin d,
        ∫ x, japaneseBracket x * |partialDeriv k (sol.u t') x| ≤
          (C_B / Real.sqrt (t' - t₀)) * M_g +
            ((d : ℝ) * C_A * C_B) * ∫ s in t₀..t', N s / Real.sqrt (t' - s) := fun k ↦ by
      have hdk_mem : MemWeightedL1 1 (partialDeriv k (sol.u t')) := by
        rw [memWeightedL1_iff]
        refine hdom_u.mono' ((continuous_japaneseBracket.rpow_const fun _ ↦ Or.inl
            (japaneseBracket_pos _).ne').mul
            (sol.contDiff_partialDeriv_u k t').continuous).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.rpow_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x)]
        have h1 := mul_le_mul_of_nonneg_left
          ((hbu t' ⟨ht'.le, ht'le⟩ x).2.2.1 k) (japaneseBracket_nonneg x)
        have h2 : japaneseBracket x * (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) =
            Cu * japaneseBracket x ^ (-((d : ℝ) + 2)) := by
          rw [← bracket_mul_decay x]; ring
        linarith
      refine integral_japaneseBracket_abs_le_of_pairing hdk_mem fun F hF_cd hF_supp hF_abs ↦ ?_
      obtain ⟨bsol⟩ := exists_bracketBackwardSolution hB hU_open ht' hLy0 hyK' hyLip'
        hε hF_cd hF_supp
      obtain ⟨Cp, hCp, hbp⟩ := bsol.exists_growth_bound
      have hdom_p : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
        (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul (Cu * Cp)
      let Φ : ℝ → ℝ := fun s ↦ ∫ x, partialDeriv k (sol.u s) x * bsol.psi s x
      let Φ' : ℝ → ℝ := fun s ↦ (∫ x, sol.dkt k s x * bsol.psi s x) +
        ∫ x, partialDeriv k (sol.u s) x * bsol.psit s x
      have hΦ_cont : ContinuousOn Φ (Icc t₀ t') := continuousOn_of_dominated
        (fun s _ ↦ ((sol.contDiff_partialDeriv_u k s).continuous.mul
          (bsol.contDiff_psi s).continuous).aestronglyMeasurable)
        (fun s hs ↦ Eventually.of_forall fun x ↦
          norm_mul_le_of_decay_growth hCu ((hbu s ⟨hs.1, hs.2.trans ht'le⟩ x).2.2.1 k)
            (hbp s hs x).1)
        hdom_p
        (Eventually.of_forall fun x ↦ (((sol.continuous_time_fields x).2.2.1 k).mul
          (bsol.continuous_time_fields x).1).continuousOn)
      have hΦ'_cont : ContinuousOn Φ' (Icc t₀ t') :=
        (continuousOn_of_dominated (s := Icc t₀ t')
          (fun s _ ↦ ((continuous_dkt sol k s).mul
            (bsol.contDiff_psi s).continuous).aestronglyMeasurable)
          (fun s hs ↦ Eventually.of_forall fun x ↦
            norm_mul_le_of_decay_growth hCu ((hbu s ⟨hs.1, hs.2.trans ht'le⟩ x).2.2.2.1 k)
              (hbp s hs x).1) hdom_p
          (Eventually.of_forall fun x ↦ (((sol.continuous_time_fields x).2.2.2.1 k).mul
            (bsol.continuous_time_fields x).1).continuousOn)).add
        (continuousOn_of_dominated (s := Icc t₀ t')
          (fun s _ ↦ ((sol.contDiff_partialDeriv_u k s).continuous.mul
            (continuous_psit bsol s)).aestronglyMeasurable)
          (fun s hs ↦ Eventually.of_forall fun x ↦
            norm_mul_le_of_decay_growth hCu ((hbu s ⟨hs.1, hs.2.trans ht'le⟩ x).2.2.1 k)
              (hbp s hs x).2.1) hdom_p
          (Eventually.of_forall fun x ↦ (((sol.continuous_time_fields x).2.2.1 k).mul
            (bsol.continuous_time_fields x).2).continuousOn))
      have hΦ_deriv : ∀ s ∈ Ioo t₀ t', HasDerivAt Φ (Φ' s) s := fun s hs ↦ by
        have hs_icc' := Ioo_subset_Icc_self hs
        have hs_icc : s ∈ Icc t₀ t₁ := ⟨hs_icc'.1, hs_icc'.2.trans ht'le⟩
        have hdom2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
            (2 * (Cu * Cp)) * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
          (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul _
        have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hs.1 hs.2)
          (F' := fun τ x ↦ sol.dkt k τ x * bsol.psi τ x +
            partialDeriv k (sol.u τ) x * bsol.psit τ x)
          (Eventually.of_forall fun τ ↦ ((sol.contDiff_partialDeriv_u k τ).continuous.mul
            (bsol.contDiff_psi τ).continuous).aestronglyMeasurable)
          (hdom_p.mono' ((sol.contDiff_partialDeriv_u k s).continuous.mul
            (bsol.contDiff_psi s).continuous).aestronglyMeasurable
            (Eventually.of_forall fun x ↦
              norm_mul_le_of_decay_growth hCu ((hbu s hs_icc x).2.2.1 k) (hbp s hs_icc' x).1))
          (((continuous_dkt sol k s).mul (bsol.contDiff_psi s).continuous).add
            ((sol.contDiff_partialDeriv_u k s).continuous.mul
              (continuous_psit bsol s))).aestronglyMeasurable
          (Eventually.of_forall fun x τ hτ ↦ by
            have hτ' := Ioo_subset_Icc_self hτ
            have hτ1 : τ ∈ Icc t₀ t₁ := ⟨hτ'.1, hτ'.2.trans ht'le⟩
            have h1 := norm_mul_le_of_decay_growth hCu
              ((hbu τ hτ1 x).2.2.2.1 k) (hbp τ hτ' x).1
            have h2 := norm_mul_le_of_decay_growth hCu
              ((hbu τ hτ1 x).2.2.1 k) (hbp τ hτ' x).2.1
            calc ‖sol.dkt k τ x * bsol.psi τ x + partialDeriv k (sol.u τ) x * bsol.psit τ x‖
                ≤ ‖sol.dkt k τ x * bsol.psi τ x‖ +
                  ‖partialDeriv k (sol.u τ) x * bsol.psit τ x‖ := norm_add_le _ _
              _ ≤ 2 * (Cu * Cp) * japaneseBracket x ^ (-((d : ℝ) + 2)) := by linarith)
          hdom2
          (Eventually.of_forall fun x τ hτ ↦ by
            have hτ1 : τ ∈ Ioo t₀ t₁ := ⟨hτ.1, lt_of_lt_of_le hτ.2 ht'le⟩
            exact ((sol.hasDerivAt_partialDeriv_u k x hτ1).mul
              (bsol.hasDerivAt_psi x hτ)).congr_deriv (by ring))).2
        refine hd.congr_deriv (integral_add ?_ ?_)
        · exact hdom_p.mono' ((continuous_dkt sol k s).mul
            (bsol.contDiff_psi s).continuous).aestronglyMeasurable
            (Eventually.of_forall fun x ↦
              norm_mul_le_of_decay_growth hCu ((hbu s hs_icc x).2.2.2.1 k) (hbp s hs_icc' x).1)
        · exact hdom_p.mono' ((sol.contDiff_partialDeriv_u k s).continuous.mul
            (continuous_psit bsol s)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦
              norm_mul_le_of_decay_growth hCu ((hbu s hs_icc x).2.2.1 k) (hbp s hs_icc' x).2.1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht'.le hΦ_cont hΦ_deriv
        (hΦ'_cont.intervalIntegrable_of_Icc ht'.le)
      have hΦt' : Φ t' = ∫ x, partialDeriv k (sol.u t') x * (japaneseBracket x * F x) := by
        simp only [Φ, bsol.psi_term]
      have hΦ0 : Φ t₀ ≤ (C_B / Real.sqrt (t' - t₀)) * M_g := by
        have hibp0 : Φ t₀ = -∫ x, g x * partialDeriv k (bsol.psi t₀) x := by
          have h1 := integral_mul_partialDeriv_eq_neg k (f := bsol.psi t₀) (g := sol.u t₀)
            (hdom_p.mono' ((continuous_partialDeriv_of_contDiff (by simp) k
              (bsol.contDiff_psi t₀)).mul (sol.contDiff_u t₀).continuous).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by
                rw [mul_comm]
                exact norm_mul_le_of_decay_growth hCu (hbu t₀ (left_mem_Icc.2 ht.le) x).1
                  ((hbp t₀ (left_mem_Icc.2 ht'.le) x).2.2.1 k)))
            (hdom_p.mono' ((bsol.contDiff_psi t₀).continuous.mul
              (sol.contDiff_partialDeriv_u k t₀).continuous).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by
                rw [mul_comm]; exact norm_mul_le_of_decay_growth hCu
                  ((hbu t₀ (left_mem_Icc.2 ht.le) x).2.2.1 k)
                  (hbp t₀ (left_mem_Icc.2 ht'.le) x).1))
            (hdom_p.mono' ((bsol.contDiff_psi t₀).continuous.mul
              (sol.contDiff_u t₀).continuous).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by
                rw [mul_comm]
                exact norm_mul_le_of_decay_growth hCu (hbu t₀ (left_mem_Icc.2 ht.le) x).1
                  (hbp t₀ (left_mem_Icc.2 ht'.le) x).1))
            (fun x ↦ (bsol.contDiff_psi t₀).differentiable (by simp) x)
            (fun x ↦ (sol.contDiff_u t₀).differentiable (by simp) x)
          have hl : Φ t₀ = ∫ x, bsol.psi t₀ x * partialDeriv k (sol.u t₀) x :=
            integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
          have hr : (fun x ↦ partialDeriv k (bsol.psi t₀) x * sol.u t₀ x) =
              fun x ↦ g x * partialDeriv k (bsol.psi t₀) x :=
            funext fun x ↦ by rw [sol.u_init, mul_comm]
          rw [hl, h1, hr]
        rw [hibp0]
        have hg_abs_int : Integrable (fun x ↦ japaneseBracket x * |g x|) volume := by
          have h0 := (sol.memParabolicInitialSpace_u (left_mem_Icc.2 ht.le)).1.1
          rw [show sol.u t₀ = g from funext sol.u_init] at h0
          have h1 : Integrable (fun x ↦ japaneseBracket x * g x) volume := by
            simpa [memWeightedL1_iff, Real.rpow_one] using h0
          refine h1.norm.congr (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x)]
        have hint_g : Integrable (fun x ↦ -(g x * partialDeriv k (bsol.psi t₀) x)) volume := by
          have hg_c : Continuous g := by
            rw [show g = sol.u t₀ from (funext sol.u_init).symm]
            exact (sol.contDiff_u t₀).continuous
          exact (hdom_p.mono' ((hg_c.mul (continuous_partialDeriv_of_contDiff (by simp) k
            (bsol.contDiff_psi t₀))).aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
              have h0 := (hbu t₀ (left_mem_Icc.2 ht.le) x).1
              rw [sol.u_init] at h0; exact norm_mul_le_of_decay_growth hCu h0
                ((hbp t₀ (left_mem_Icc.2 ht'.le) x).2.2.1 k))).neg
        rw [← integral_neg]
        calc ∫ x, -(g x * partialDeriv k (bsol.psi t₀) x)
            ≤ ∫ x, (C_B / Real.sqrt (t' - t₀)) * (japaneseBracket x * |g x|) := by
              refine integral_mono hint_g (hg_abs_int.const_mul _) fun x ↦ ?_
              have hbd := bsol.abs_partialDeriv_psi_le hB hyK' zero_le_one hF_abs
                ⟨le_rfl, ht'⟩ k x
              simp only [mul_one] at hbd
              have hbd2 : |partialDeriv k (bsol.psi t₀) x| ≤
                  (C_B / Real.sqrt (t' - t₀)) * japaneseBracket x :=
                hbd.trans (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hCB_le (Real.sqrt_nonneg _))
                  (japaneseBracket_nonneg x))
              have h1 : -(g x * partialDeriv k (bsol.psi t₀) x) ≤
                  |g x| * |partialDeriv k (bsol.psi t₀) x| := by
                simpa [abs_mul] using neg_le_abs (g x * partialDeriv k (bsol.psi t₀) x)
              have h2 := mul_le_mul_of_nonneg_left hbd2 (abs_nonneg (g x))
              linarith
          _ = (C_B / Real.sqrt (t' - t₀)) * M_g := integral_const_mul _ _
      have hΦ'_bound : ∀ s ∈ Ioo t₀ t',
          Φ' s ≤ ((d : ℝ) * C_A * C_B) * (N s / Real.sqrt (t' - s)) := fun s hs ↦ by
        have hs_icc' := Ioo_subset_Icc_self hs
        have hs_icc : s ∈ Icc t₀ t₁ := ⟨hs_icc'.1, hs_icc'.2.trans ht'le⟩
        have hys : y s ∈ K := hyK s hs_icc
        dsimp only [Φ']
        rw [partialDeriv_backward_pairing_eq hB hyK sol ht' ht'le bsol k hs]
        have hpt_ij : ∀ i j : Fin d,
            -(∫ x, partialDeriv i (bsol.psi s) x *
              partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
              partialDeriv j (sol.u s) x) ≤
            (C_A * (C_B / Real.sqrt (t' - s))) *
              ∫ x, japaneseBracket x * |partialDeriv j (sol.u s) x| := fun i j ↦ by
          have hint_l : Integrable (fun x ↦ -(partialDeriv i (bsol.psi s) x *
              partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
              partialDeriv j (sol.u s) x)) volume :=
            ((hdom_p.const_mul C_A).mono'
              (((continuous_partialDeriv_of_contDiff (by simp) i (bsol.contDiff_psi s)).mul
                (continuous_partialDeriv_of_contDiff (by simp) k
                  (hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) hys i j))).mul
                (sol.contDiff_partialDeriv_u j s).continuous).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by
                simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
                have hdA :
                    |partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x| ≤
                      C_A := by
                  rw [partialDeriv_apply]
                  simpa using hB.mollifyDiffusionEntry_abs_fderiv_le (mollifierBump d hε) hys
                    i j x (EuclideanSpace.single k 1)
                have h1 := mul_le_mul ((hbp s hs_icc' x).2.2.1 i) hdA (abs_nonneg _)
                  (mul_nonneg hCp (japaneseBracket_nonneg x))
                have h2 := mul_le_mul h1 ((hbu s hs_icc x).2.2.1 j) (abs_nonneg _)
                  (mul_nonneg (mul_nonneg hCp (japaneseBracket_nonneg x)) hB.C_A_nonneg)
                have h3 : Cp * japaneseBracket x * C_A *
                    (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) =
                    C_A * (Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) := by
                  rw [← bracket_mul_decay x]; ring
                linarith)).neg
          have hint_r : Integrable (fun x ↦ japaneseBracket x *
              |partialDeriv j (sol.u s) x|) volume :=
            hdom_u.mono' (continuous_japaneseBracket.mul
              (sol.contDiff_partialDeriv_u j s).continuous.abs).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x), abs_abs]
                have h1 := mul_le_mul_of_nonneg_left
                  ((hbu s hs_icc x).2.2.1 j) (japaneseBracket_nonneg x)
                have h2 : japaneseBracket x * (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) =
                    Cu * japaneseBracket x ^ (-((d : ℝ) + 2)) := by
                  rw [← bracket_mul_decay x]; ring
                linarith)
          rw [← integral_neg]
          calc ∫ x, -(partialDeriv i (bsol.psi s) x *
                  partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
                  partialDeriv j (sol.u s) x)
              ≤ ∫ x, (C_A * (C_B / Real.sqrt (t' - s))) *
                  (japaneseBracket x * |partialDeriv j (sol.u s) x|) := by
                refine integral_mono hint_l (hint_r.const_mul _) fun x ↦ ?_
                have hpsi_bd := bsol.abs_partialDeriv_psi_le hB hyK' zero_le_one hF_abs
                  ⟨hs.1.le, hs.2⟩ i x
                simp only [mul_one] at hpsi_bd
                have hpsi_bd2 : |partialDeriv i (bsol.psi s) x| ≤
                    (C_B / Real.sqrt (t' - s)) * japaneseBracket x :=
                  hpsi_bd.trans (mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right hCB_le (Real.sqrt_nonneg _))
                    (japaneseBracket_nonneg x))
                have hdA :
                    |partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x| ≤
                      C_A := by
                  rw [partialDeriv_apply]
                  simpa using hB.mollifyDiffusionEntry_abs_fderiv_le (mollifierBump d hε) hys
                    i j x (EuclideanSpace.single k 1)
                have h1 : -(partialDeriv i (bsol.psi s) x *
                    partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
                    partialDeriv j (sol.u s) x) ≤
                    |partialDeriv i (bsol.psi s) x| *
                    |partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x| *
                    |partialDeriv j (sol.u s) x| := by
                  simpa [abs_mul] using neg_le_abs (partialDeriv i (bsol.psi s) x *
                    partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
                    partialDeriv j (sol.u s) x)
                have h2 := mul_le_mul hpsi_bd2 hdA (abs_nonneg _)
                  (mul_nonneg (div_nonneg hCB (Real.sqrt_nonneg _)) (japaneseBracket_nonneg x))
                have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (partialDeriv j (sol.u s) x))
                linarith
            _ = (C_A * (C_B / Real.sqrt (t' - s))) *
                  ∫ x, japaneseBracket x * |partialDeriv j (sol.u s) x| := integral_const_mul _ _
        calc -(∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
                partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
                partialDeriv j (sol.u s) x)
            = ∑ i : Fin d, ∑ j : Fin d, -(∫ x, partialDeriv i (bsol.psi s) x *
                partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
                partialDeriv j (sol.u s) x) := by
              simp only [Finset.sum_neg_distrib]
          _ ≤ ∑ _i : Fin d, ∑ j : Fin d, (C_A * (C_B / Real.sqrt (t' - s))) *
                ∫ x, japaneseBracket x * |partialDeriv j (sol.u s) x| :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt_ij i j
          _ = ((d : ℝ) * C_A * C_B) * (N s / Real.sqrt (t' - s)) := by
              simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, N]
              ring
      have hint_Φ' : ∫ s in t₀..t', Φ' s ≤
          ((d : ℝ) * C_A * C_B) * ∫ s in t₀..t', N s / Real.sqrt (t' - s) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le ht'.le, intervalIntegral.integral_of_le ht'.le]
        have hIoo_ae : ∀ᵐ s ∂(volume.restrict (Ioc t₀ t')), s ∈ Ioo t₀ t' := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t' := by rw [ae_iff]; simp
          filter_upwards [hne] with s hs hmem
          exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
        refine setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht'.le).mp
            (hΦ'_cont.intervalIntegrable_of_Icc ht'.le))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht'.le).mp (hNdiv_int.const_mul _)) ?_
        filter_upwards [hIoo_ae] with s hs; exact hΦ'_bound s hs
      rw [← hΦt']; linarith
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hper_k k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hsum
    have hc1 : (d : ℝ) * (C_B / Real.sqrt (t' - t₀) * M_g) =
        ((d : ℝ) * C_B / Real.sqrt (t' - t₀)) * M_g := by ring
    have hc2 : (d : ℝ) * ((d : ℝ) * C_A * C_B * ∫ s in t₀..t', N s / Real.sqrt (t' - s)) =
        ((d : ℝ) ^ 2 * C_A * C_B) * ∫ s in t₀..t', N s / Real.sqrt (t' - s) := by ring
    dsimp only [N]; linarith
  let H : ℝ → ℝ := fun s ↦ Real.exp (-M * (s - t₀)) * Real.sqrt (s - t₀) * N s
  have hH_nn : ∀ s, 0 ≤ H s := fun s ↦
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (hN_nn s)
  have hH_cont : ContinuousOn H (Icc t₀ t₁) :=
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      (continuous_id.sub continuous_const).sqrt).continuousOn).mul hN_cont
  obtain ⟨t_star, ht_star_mem, ht_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hH_cont
  have hH_star_le : H t_star ≤ 2 * (d : ℝ) * C_B * M_g := by
    rcases eq_or_lt_of_le ht_star_mem.1 with rfl | ht_star_gt
    · have h0 : H t₀ = 0 := by simp [H]
      rw [h0]; positivity
    · set L : ℝ := t_star - t₀
      have hL : 0 < L := sub_pos.mpr ht_star_gt
      have hv := hvol t_star ⟨ht_star_gt, ht_star_mem.2⟩
      have hfac_nn : 0 ≤ Real.exp (-M * L) * Real.sqrt L :=
        mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hv hfac_nn
      have hterm1 : Real.exp (-M * L) * Real.sqrt L *
          ((d : ℝ) * C_B / Real.sqrt L * M_g) ≤ (d : ℝ) * C_B * M_g := by
        have hsq_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
        have heq : Real.exp (-M * L) * Real.sqrt L * ((d : ℝ) * C_B / Real.sqrt L * M_g) =
            Real.exp (-M * L) * ((d : ℝ) * C_B * M_g) := by field_simp [hsq_ne]
        rw [heq]
        have hexp : Real.exp (-M * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hnn : 0 ≤ (d : ℝ) * C_B * M_g := by positivity
        nlinarith
      have hint_ker : Real.exp (-M * L) * ∫ s in t₀..t_star, N s / Real.sqrt (t_star - s) ≤
          H t_star * (8 / (Real.sqrt M * Real.sqrt L)) := by
        have hsimp : ∀ s : ℝ, L - (t_star - s) = s - t₀ := fun s ↦ by dsimp only [L]; ring
        have hshift : ∫ s in t₀..t_star,
            Real.exp (-M * (t_star - s)) / (Real.sqrt (t_star - s) * Real.sqrt (s - t₀)) =
            ∫ τ in (0 : ℝ)..L,
              Real.exp (-M * τ) / (Real.sqrt τ * Real.sqrt (L - τ)) := by
          have h := intervalIntegral.integral_comp_sub_left
            (fun τ ↦ Real.exp (-M * τ) / (Real.sqrt τ * Real.sqrt (L - τ))) t_star
            (a := t₀) (b := t_star)
          simpa only [sub_self, hsimp] using h
        have hker_int : IntervalIntegrable (fun s ↦
            Real.exp (-M * (t_star - s)) / (Real.sqrt (t_star - s) * Real.sqrt (s - t₀)))
            volume t₀ t_star := by
          have h := ((intervalIntegrable_exp_div_sqrt_mul_sqrt hL (M := M)).comp_sub_left
            t_star).symm
          have h1 : t_star - L = t₀ := by dsimp only [L]; ring
          have h' : IntervalIntegrable (fun s ↦
              Real.exp (-M * (t_star - s)) /
                (Real.sqrt (t_star - s) * Real.sqrt (L - (t_star - s)))) volume t₀ t_star := by
            simpa only [sub_zero, h1] using h
          simpa only [hsimp] using h'
        have hNdiv_int := hNdiv_int_all t_star ⟨ht_star_gt, ht_star_mem.2⟩
        have hmono : ∫ s in t₀..t_star, Real.exp (-M * L) * (N s / Real.sqrt (t_star - s)) ≤
            ∫ s in t₀..t_star, H t_star *
              (Real.exp (-M * (t_star - s)) / (Real.sqrt (t_star - s) * Real.sqrt (s - t₀))) := by
          rw [intervalIntegral.integral_of_le ht_star_gt.le,
            intervalIntegral.integral_of_le ht_star_gt.le]
          refine setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_star_gt.le).mp
              (hNdiv_int.const_mul _))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_star_gt.le).mp
              (hker_int.const_mul _))
            measurableSet_Ioc fun s hs ↦ ?_
          have hs_gt : 0 < s - t₀ := sub_pos.mpr hs.1
          have hsq_pos : 0 < Real.sqrt (s - t₀) := Real.sqrt_pos.mpr hs_gt
          have hHs : H s ≤ H t_star := ht_star_max ⟨hs.1.le, hs.2.trans ht_star_mem.2⟩
          have hN_le : Real.exp (-M * (s - t₀)) * N s ≤ H t_star / Real.sqrt (s - t₀) := by
            rw [le_div_iff₀ hsq_pos]; dsimp only [H] at hHs; linarith
          have hexp_split : Real.exp (-M * L) =
              Real.exp (-M * (t_star - s)) * Real.exp (-M * (s - t₀)) := by
            rw [← Real.exp_add]; congr 1; dsimp only [L]; ring
          rw [hexp_split]
          have h1 : Real.exp (-M * (t_star - s)) * Real.exp (-M * (s - t₀)) *
              (N s / Real.sqrt (t_star - s)) =
              (Real.exp (-M * (t_star - s)) / Real.sqrt (t_star - s)) *
                (Real.exp (-M * (s - t₀)) * N s) := by ring
          have h2 : H t_star * (Real.exp (-M * (t_star - s)) /
              (Real.sqrt (t_star - s) * Real.sqrt (s - t₀))) =
              (Real.exp (-M * (t_star - s)) / Real.sqrt (t_star - s)) *
                (H t_star / Real.sqrt (s - t₀)) := by ring
          rw [h1, h2]; exact mul_le_mul_of_nonneg_left hN_le
            (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
        have hker_le : ∫ τ in (0 : ℝ)..L,
            Real.exp (-M * τ) / (Real.sqrt τ * Real.sqrt (L - τ)) ≤
            8 / (Real.sqrt M * Real.sqrt L) := by
          have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
          have h1 := integral_exp_div_sqrt_mul_sqrt_le hL hM
          have h2 : ∫ τ in (0 : ℝ)..L,
              Real.exp (-M * τ) / (Real.sqrt τ * Real.sqrt (L - τ)) ≤
              (8 / Real.sqrt M) / Real.sqrt L := (le_div_iff₀ hsqL_pos).mpr (by linarith)
          rwa [div_div] at h2
        exact hmono.trans (by rw [hshift]; exact mul_le_mul_of_nonneg_left hker_le (hH_nn t_star))
      have hterm2 : Real.exp (-M * L) * Real.sqrt L *
          (((d : ℝ) ^ 2 * C_A * C_B) * ∫ s in t₀..t_star, N s / Real.sqrt (t_star - s)) ≤
          H t_star / 2 := by
        have hre : Real.exp (-M * L) * Real.sqrt L *
            (((d : ℝ) ^ 2 * C_A * C_B) * ∫ s in t₀..t_star, N s / Real.sqrt (t_star - s)) =
            ((d : ℝ) ^ 2 * C_A * C_B * Real.sqrt L) *
              (Real.exp (-M * L) * ∫ s in t₀..t_star, N s / Real.sqrt (t_star - s)) := by ring
        rw [hre]
        have hc_nn : 0 ≤ (d : ℝ) ^ 2 * C_A * C_B * Real.sqrt L := by
          have := hB.C_A_nonneg; positivity
        have h1 := mul_le_mul_of_nonneg_left hint_ker hc_nn
        have hsqL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
        have hsqM : Real.sqrt M = 16 * (d : ℝ) ^ 2 * C_A * C_B + 1 := by
          rw [show M = l1GradExponent d lam Lam C_A T from rfl, l1GradExponent_apply]
          exact Real.sqrt_sq hM_root.le
        have h2 : ((d : ℝ) ^ 2 * C_A * C_B * Real.sqrt L) *
            (H t_star * (8 / (Real.sqrt M * Real.sqrt L))) =
            H t_star * ((8 * (d : ℝ) ^ 2 * C_A * C_B) / Real.sqrt M) := by
          field_simp [hsqL]
        have hfrac : (8 * (d : ℝ) ^ 2 * C_A * C_B) / Real.sqrt M ≤ 1 / 2 := by
          rw [hsqM, div_le_div_iff₀ hM_root two_pos]; linarith
        have h3 := mul_le_mul_of_nonneg_left hfrac (hH_nn t_star)
        linarith
      have hH_eq : H t_star = Real.exp (-M * L) * Real.sqrt L * N t_star := rfl
      rw [mul_add] at hmul; linarith
  have hHt : H t ≤ 2 * (d : ℝ) * C_B * M_g :=
    (ht_star_max ⟨htmem.1.le, htmem.2⟩).trans hH_star_le
  have hsq_pos : 0 < Real.sqrt (t - t₀) := Real.sqrt_pos.mpr (sub_pos.mpr htmem.1)
  have hexp_le : Real.exp (M * (t - t₀)) ≤ Real.exp (M * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp only [T]; linarith [htmem.2]) hM.le)
  have hN_eq : N t = H t * (Real.exp (M * (t - t₀)) / Real.sqrt (t - t₀)) := by
    dsimp only [H]
    have hmul_exp : Real.exp (-M * (t - t₀)) * Real.exp (M * (t - t₀)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hsq_ne : Real.sqrt (t - t₀) ≠ 0 := hsq_pos.ne'
    calc N t = (Real.exp (-M * (t - t₀)) * Real.exp (M * (t - t₀))) * N t := by
          rw [hmul_exp, one_mul]
      _ = Real.exp (-M * (t - t₀)) * Real.sqrt (t - t₀) * N t *
          (Real.exp (M * (t - t₀)) / Real.sqrt (t - t₀)) := by field_simp [hsq_ne]
  have h1 := mul_le_mul hHt (div_le_div_of_nonneg_right hexp_le hsq_pos.le)
    (div_nonneg (Real.exp_pos _).le hsq_pos.le) (by positivity)
  have hconst : 2 * (d : ℝ) * C_B * M_g * (Real.exp (M * T) / Real.sqrt (t - t₀)) =
      (l1GradConst d lam Lam C_A T / Real.sqrt (t - t₀)) * M_g := by
    rw [l1GradConst_apply]; dsimp only [C_B, M]; ring
  dsimp only [N] at hN_eq; linarith

end ForwardL1Gradient

/-! ### 2. Two-curve `L¹₁` stability estimate -/

section TwoCurveL1Stability

/-- Auxiliary two-solution pairing derivative identity: pairing `u₁ - u₂` with the backward
solution `bsol` for `(y₁, ε₁)` cancels the `A₁` divergence terms, leaving `(A₁ - A₂) ∂u₂`. -/
private lemma diff_backward_pairing_eq {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin m)} {ε₁ ε₂ : ℝ} {hε₁ : 0 < ε₁} {hε₂ : 0 < ε₂}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hy₁K : ∀ t ∈ Icc t₀ t₁, y₁ t ∈ K)
    (hy₂K : ∀ t ∈ Icc t₀ t₁, y₂ t ∈ K) {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol₁ : DecayingForwardSolution A y₁ hε₁ ht g₁)
    (sol₂ : DecayingForwardSolution A y₂ hε₂ ht g₂)
    {t' : ℝ} (ht' : t₀ < t') (ht'le : t' ≤ t₁)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (bsol : BracketBackwardSolution A y₁ hε₁ ht' F)
    {s : ℝ} (hs : s ∈ Ioo t₀ t') :
    (∫ x, (sol₁.ut s x - sol₂.ut s x) * bsol.psi s x) +
        (∫ x, (sol₁.u s x - sol₂.u s x) * bsol.psit s x) =
      -∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
        (mollifyDiffusionEntry (mollifierBump d hε₁) (A (y₁ s)) i j x -
          mollifyDiffusionEntry (mollifierBump d hε₂) (A (y₂ s)) i j x) *
        partialDeriv j (sol₂.u s) x := by
  have hs_icc' : s ∈ Icc t₀ t' := Ioo_subset_Icc_self hs
  have hs_icc : s ∈ Icc t₀ t₁ := ⟨hs_icc'.1, hs_icc'.2.trans ht'le⟩
  have hy1s : y₁ s ∈ K := hy₁K s hs_icc
  have hy2s : y₂ s ∈ K := hy₂K s hs_icc
  have hLam0 : 0 ≤ Lam := (lt_of_lt_of_le hB.lam_pos hB.lam_le_Lam).le
  obtain ⟨Cu₁, hCu₁, hbu₁⟩ := sol₁.exists_decay_bound
  obtain ⟨Cu₂, hCu₂, hbu₂⟩ := sol₂.exists_decay_bound
  set Cu := Cu₁ + Cu₂
  have hCu : 0 ≤ Cu := add_nonneg hCu₁ hCu₂
  obtain ⟨Cp, hCp, hbp⟩ := bsol.exists_growth_bound
  let a₁ := mollifyDiffusionEntry (mollifierBump d hε₁) (A (y₁ s))
  let a₂ := mollifyDiffusionEntry (mollifierBump d hε₂) (A (y₂ s))
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ sol₁.u s x - sol₂.u s x
  let F₁ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    ∑ j : Fin d, a₁ i j x * partialDeriv j (sol₁.u s) x
  let F₂ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    ∑ j : Fin d, a₂ i j x * partialDeriv j (sol₂.u s) x
  let Fdiff : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ F₁ i x - F₂ i x
  have hF_prop : ∀ i, ContDiff ℝ 2 (Fdiff i) ∧ ∃ CF ≥ 0, ∀ x,
      |Fdiff i x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      ∀ a, |partialDeriv a (Fdiff i) x| ≤
        CF * japaneseBracket x ^ (-((d : ℝ) + 3)) := fun i ↦ by
    obtain ⟨h1cd, CF₁, hCF₁, hb1⟩ := flux_contDiff_and_decay hB sol₁ hs_icc hy1s i
    obtain ⟨h2cd, CF₂, hCF₂, hb2⟩ := flux_contDiff_and_decay hB sol₂ hs_icc hy2s i
    refine ⟨h1cd.sub h2cd, CF₁ + CF₂, add_nonneg hCF₁ hCF₂, fun x ↦
      ⟨(abs_sub _ _).trans (by linarith [(hb1 x).1, (hb2 x).1]), fun a ↦ by
        rw [partialDeriv_sub a (h1cd.differentiable (by simp) x)
          (h2cd.differentiable (by simp) x)]
        exact (abs_sub _ _).trans (by linarith [(hb1 x).2.1 a, (hb2 x).2.1 a])⟩⟩
  have hA1_cd : ∀ i j, ContDiff ℝ ∞ (a₁ i j) := fun i j ↦
    hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε₁) hy1s i j
  have hA2_cd : ∀ i j, ContDiff ℝ ∞ (a₂ i j) := fun i j ↦
    hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε₂) hy2s i j
  have hA1_bd : ∀ i j x, |a₁ i j x| ≤ Lam := fun i j x ↦
    hB.mollifyDiffusionEntry_abs_le (mollifierBump d hε₁) hy1s i j x
  have hA2_bd : ∀ i j x, |a₂ i j x| ≤ Lam := fun i j x ↦
    hB.mollifyDiffusionEntry_abs_le (mollifierBump d hε₂) hy2s i j x
  have hpd_psi_c : ∀ i, Continuous (partialDeriv i (bsol.psi s)) := fun i ↦
    continuous_partialDeriv_of_contDiff (by simp) i (bsol.contDiff_psi s)
  have hbw : ∀ x, |w x| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      ∀ j, |partialDeriv j w x| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) := fun x ↦
    ⟨(abs_sub _ _).trans
      (by dsimp only [Cu]; linarith [(hbu₁ s hs_icc x).1, (hbu₂ s hs_icc x).1]),
      fun j ↦ by
        rw [partialDeriv_sub j ((sol₁.contDiff_u s).differentiable (by simp) x)
          ((sol₂.contDiff_u s).differentiable (by simp) x)]
        have h1 := (hbu₁ s hs_icc x).2.2.1 j
        have h2 := (hbu₂ s hs_icc x).2.2.1 j
        exact (abs_sub _ _).trans (by dsimp only [Cu]; linarith)⟩
  have hpdw : ∀ j x, partialDeriv j w x =
      partialDeriv j (sol₁.u s) x - partialDeriv j (sol₂.u s) x := fun j x ↦
    partialDeriv_sub j ((sol₁.contDiff_u s).differentiable (by simp) x)
      ((sol₂.contDiff_u s).differentiable (by simp) x)
  have hpdw_c : ∀ j, Continuous (partialDeriv j w) := fun j ↦ by
    rw [funext (hpdw j)]; exact (sol₁.contDiff_partialDeriv_u j s).continuous.sub
      (sol₂.contDiff_partialDeriv_u j s).continuous
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul (Cu * Cp)
  have hint_main : ∀ i j, Integrable (fun x ↦ partialDeriv i (bsol.psi s) x *
      a₁ i j x * partialDeriv j w x) volume := fun i j ↦
    (hdom.const_mul Lam).mono'
      (((hpd_psi_c i).mul (hA1_cd i j).continuous).mul (hpdw_c j)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 := mul_le_mul ((hbp s hs_icc' x).2.2.1 i) (hA1_bd i j x) (abs_nonneg _)
          (mul_nonneg hCp (japaneseBracket_nonneg x))
        have h2 := mul_le_mul h1 ((hbw x).2 j) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hCp (japaneseBracket_nonneg x)) hLam0)
        have h3 : Cp * japaneseBracket x * Lam * (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) =
            Lam * (Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) := by
          rw [← bracket_mul_decay x]; ring
        linarith)
  have hint_diff : ∀ i j, Integrable (fun x ↦ partialDeriv i (bsol.psi s) x *
      (a₁ i j x - a₂ i j x) * partialDeriv j (sol₂.u s) x) volume := fun i j ↦
    (hdom.const_mul (2 * Lam)).mono'
      (((hpd_psi_c i).mul ((hA1_cd i j).continuous.sub (hA2_cd i j).continuous)).mul
        (sol₂.contDiff_partialDeriv_u j s).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hdA : |a₁ i j x - a₂ i j x| ≤ 2 * Lam :=
          (abs_sub _ _).trans (by linarith [hA1_bd i j x, hA2_bd i j x])
        have hu2 :
            |partialDeriv j (sol₂.u s) x| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) :=
          ((hbu₂ s hs_icc x).2.2.1 j).trans (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left hCu₁) (Real.rpow_nonneg (japaneseBracket_nonneg x) _))
        have h1 := mul_le_mul ((hbp s hs_icc' x).2.2.1 i) hdA (abs_nonneg _)
          (mul_nonneg hCp (japaneseBracket_nonneg x))
        have h2 := mul_le_mul h1 hu2 (abs_nonneg _)
          (mul_nonneg (mul_nonneg hCp (japaneseBracket_nonneg x)) (by linarith))
        have h3 : Cp * japaneseBracket x * (2 * Lam) *
            (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) =
            2 * Lam * (Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) := by
          rw [← bracket_mul_decay x]; ring
        linarith)
  have hterm1 : ∫ x, (sol₁.ut s x - sol₂.ut s x) * bsol.psi s x =
      -(∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
          a₁ i j x * partialDeriv j w x) -
      (∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
          (a₁ i j x - a₂ i j x) * partialDeriv j (sol₂.u s) x) := by
    have hdiv_fn : (fun x ↦ (sol₁.ut s x - sol₂.ut s x) * bsol.psi s x) =
        fun x ↦ ∑ i : Fin d, bsol.psi s x * partialDeriv i (Fdiff i) x := funext fun x ↦ by
      have hwt : sol₁.ut s x - sol₂.ut s x = ∑ i : Fin d, partialDeriv i (Fdiff i) x := by
        rw [sol₁.ut_eq_div hB hs_icc hy1s x, sol₂.ut_eq_div hB hs_icc hy2s x,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 := (flux_contDiff_and_decay hB sol₁ hs_icc hy1s i).1.differentiable (by simp) x
        have h2 := (flux_contDiff_and_decay hB sol₂ hs_icc hy2s i).1.differentiable (by simp) x
        exact (partialDeriv_sub i h1 h2).symm
      rw [hwt, mul_comm, Finset.mul_sum]
    rw [hdiv_fn, integral_finsetSum]
    · have hibp_sum : ∑ i : Fin d, ∫ x, bsol.psi s x * partialDeriv i (Fdiff i) x =
          -∑ i : Fin d, ∫ x, partialDeriv i (bsol.psi s) x * Fdiff i x := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        obtain ⟨hF_cd, CF, hCF, hbF⟩ := hF_prop i
        have hdomF : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
            CF * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
          (integrable_japaneseBracket_rpow_neg
            (r := (d : ℝ) + 2) (by linarith)).const_mul (CF * Cp)
        exact integral_mul_partialDeriv_eq_neg i (f := bsol.psi s) (g := Fdiff i)
          (hdomF.mono' ((hpd_psi_c i).mul hF_cd.continuous).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              rw [mul_comm]
              exact norm_mul_le_of_decay_growth hCF (hbF x).1 ((hbp s hs_icc' x).2.2.1 i)))
          (hdomF.mono' ((bsol.contDiff_psi s).continuous.mul
            (continuous_partialDeriv_of_contDiff (by simp) i hF_cd)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              rw [mul_comm]
              exact norm_mul_le_of_decay_growth hCF ((hbF x).2 i) (hbp s hs_icc' x).1))
          (hdomF.mono' ((bsol.contDiff_psi s).continuous.mul hF_cd.continuous).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              rw [mul_comm]; exact norm_mul_le_of_decay_growth hCF (hbF x).1 (hbp s hs_icc' x).1))
          (fun x ↦ (bsol.contDiff_psi s).differentiable (by simp) x)
          (fun x ↦ hF_cd.differentiable (by simp) x)
      rw [hibp_sum]
      have hsplit : ∑ i : Fin d, ∫ x, partialDeriv i (bsol.psi s) x * Fdiff i x =
          (∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
            a₁ i j x * partialDeriv j w x) +
          (∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
            (a₁ i j x - a₂ i j x) * partialDeriv j (sol₂.u s) x) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfn : (fun x ↦ partialDeriv i (bsol.psi s) x * Fdiff i x) =
            fun x ↦ ∑ j : Fin d,
              (partialDeriv i (bsol.psi s) x * a₁ i j x * partialDeriv j w x +
                partialDeriv i (bsol.psi s) x *
                  (a₁ i j x - a₂ i j x) * partialDeriv j (sol₂.u s) x) := funext fun x ↦ by
          simp only [Fdiff, F₁, F₂, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hpdw j x]; ring
        rw [hfn, integral_finsetSum]
        · rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ integral_add (hint_main i j) (hint_diff i j)
        · exact fun j _ ↦ (hint_main i j).add (hint_diff i j)
      rw [hsplit]; ring
    · intro i _
      obtain ⟨hF_cd, CF, hCF, hbF⟩ := hF_prop i
      exact ((integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul
        (CF * Cp)).mono'
        ((bsol.contDiff_psi s).continuous.mul
          (continuous_partialDeriv_of_contDiff (by simp) i hF_cd)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [mul_comm]; exact norm_mul_le_of_decay_growth hCF ((hbF x).2 i) (hbp s hs_icc' x).1)
  have hterm2 : ∫ x, (sol₁.u s x - sol₂.u s x) * bsol.psit s x =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
        a₁ i j x * partialDeriv j w x :=
    integral_mul_psit_eq_sum_grad hB bsol hs_icc' hy1s
      ((sol₁.contDiff_u s).sub (sol₂.contDiff_u s)) hCu hbw
  rw [hterm1, hterm2]; ring

/-- `ε`-independent and `L_y`-independent two-curve `L¹₁` stability estimate:
for two regularized forward solutions with `|A_{y₁, ε₁} - A_{y₂, ε₂}| ≤ Δ`,
`∫ ⟨x⟩ |u₁(t, x) - u₂(t, x)| ≤ e^{C₀ (t - t₀)} ∫ ⟨x⟩ |g₁ - g₂| + C_stab Δ ∫ ⟨x⟩ |g₂|`. -/
theorem DecayingForwardSolution.integral_japaneseBracket_abs_sub_two_curves_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    {L_y₁ L_y₂ : ℝ} (hLy₁ : 0 ≤ L_y₁) (hLy₂ : 0 ≤ L_y₂)
    {ε₁ ε₂ : ℝ} {hε₁ : 0 < ε₁} {hε₂ : 0 < ε₂}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hy₁K : ∀ t ∈ Icc t₀ t₁, y₁ t ∈ K)
    (hy₂K : ∀ t ∈ Icc t₀ t₁, y₂ t ∈ K)
    (hy₁Lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y₁ t - y₁ s‖ ≤ L_y₁ * |t - s|)
    (hy₂Lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y₂ t - y₂ s‖ ≤ L_y₂ * |t - s|)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol₁ : DecayingForwardSolution A y₁ hε₁ ht g₁)
    (sol₂ : DecayingForwardSolution A y₂ hε₂ ht g₂)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hAdiff : ∀ s ∈ Icc t₀ t₁, ∀ i j x,
      |mollifyDiffusionEntry (mollifierBump d hε₁) (A (y₁ s)) i j x -
        mollifyDiffusionEntry (mollifierBump d hε₂) (A (y₂ s)) i j x| ≤ Δ)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    ∫ x, japaneseBracket x * |sol₁.u t x - sol₂.u t x| ≤
      Real.exp ((d : ℝ) ^ 2 * (3 * Lam + C_A) * (t - t₀)) *
        (∫ x, japaneseBracket x * |g₁ x - g₂ x|) +
      l1StabilityConst d lam Lam C_A (t₁ - t₀) * Δ *
        (∫ x, japaneseBracket x * |g₂ x|) := by
  set T : ℝ := t₁ - t₀
  have hLam0 : 0 ≤ Lam := (lt_of_lt_of_le hB.lam_pos hB.lam_le_Lam).le
  set M_g2 : ℝ := ∫ x, japaneseBracket x * |g₂ x|
  have hMg2 : 0 ≤ M_g2 := integral_nonneg fun x ↦
    mul_nonneg (japaneseBracket_nonneg x) (abs_nonneg _)
  rcases eq_or_lt_of_le htmem.1 with rfl | ht_gt
  · simp_rw [sol₁.u_init, sol₂.u_init]
    have hnn : 0 ≤ l1StabilityConst d lam Lam C_A T * Δ * M_g2 :=
      mul_nonneg (mul_nonneg (l1StabilityConst_nonneg d lam Lam C_A T) hΔ) hMg2
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul]; linarith
  have hsub_mem : MemWeightedL1 1 (fun x ↦ sol₁.u t x - sol₂.u t x) := by
    have h1 : Integrable (fun x ↦ japaneseBracket x ^ (1 : ℝ) * sol₁.u t x) volume :=
      (sol₁.memParabolicInitialSpace_u htmem).1.1
    have h2 : Integrable (fun x ↦ japaneseBracket x ^ (1 : ℝ) * sol₂.u t x) volume :=
      (sol₂.memParabolicInitialSpace_u htmem).1.1
    refine (h1.sub h2).congr (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  refine integral_japaneseBracket_abs_le_of_pairing hsub_mem fun F hF_cd hF_supp hF_abs ↦ ?_
  have hy₁K' : ∀ s ∈ Icc t₀ t, y₁ s ∈ K :=
    fun s hs ↦ hy₁K s ⟨hs.1, hs.2.trans htmem.2⟩
  have hy₁Lip' : ∀ s ∈ Icc t₀ t, ∀ r ∈ Icc t₀ t, ‖y₁ s - y₁ r‖ ≤ L_y₁ * |s - r| :=
    fun s hs r hr ↦ hy₁Lip s ⟨hs.1, hs.2.trans htmem.2⟩ r ⟨hr.1, hr.2.trans htmem.2⟩
  obtain ⟨bsol⟩ := exists_bracketBackwardSolution hB hU_open ht_gt hLy₁ hy₁K' hy₁Lip'
    hε₁ hF_cd hF_supp
  obtain ⟨Cu₁, hCu₁, hbu₁⟩ := sol₁.exists_decay_bound
  obtain ⟨Cu₂, hCu₂, hbu₂⟩ := sol₂.exists_decay_bound
  set Cu := Cu₁ + Cu₂
  have hCu : 0 ≤ Cu := add_nonneg hCu₁ hCu₂
  obtain ⟨Cp, hCp, hbp⟩ := bsol.exists_growth_bound
  have hdom_p : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul (Cu * Cp)
  have hdom_u2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Cu₂ * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul Cu₂
  let Ψ : ℝ → ℝ := fun s ↦ ∫ x, (sol₁.u s x - sol₂.u s x) * bsol.psi s x
  let Ψ' : ℝ → ℝ := fun s ↦ (∫ x, (sol₁.ut s x - sol₂.ut s x) * bsol.psi s x) +
    ∫ x, (sol₁.u s x - sol₂.u s x) * bsol.psit s x
  have hΨ_cont : ContinuousOn Ψ (Icc t₀ t) := continuousOn_of_dominated
    (fun s _ ↦ (((sol₁.contDiff_u s).continuous.sub (sol₂.contDiff_u s).continuous).mul
      (bsol.contDiff_psi s).continuous).aestronglyMeasurable)
    (fun s hs ↦ Eventually.of_forall fun x ↦
      norm_mul_le_of_decay_growth hCu
        ((abs_sub _ _).trans (by linarith [(hbu₁ s ⟨hs.1, hs.2.trans htmem.2⟩ x).1,
          (hbu₂ s ⟨hs.1, hs.2.trans htmem.2⟩ x).1]))
        (hbp s hs x).1)
    hdom_p
    (Eventually.of_forall fun x ↦ ((((sol₁.continuous_time_fields x).1.sub
      (sol₂.continuous_time_fields x).1).mul (bsol.continuous_time_fields x).1)).continuousOn)
  have hΨ'_cont : ContinuousOn Ψ' (Icc t₀ t) :=
    (continuousOn_of_dominated
      (fun s _ ↦ (((continuous_ut sol₁ s).sub (continuous_ut sol₂ s)).mul
        (bsol.contDiff_psi s).continuous).aestronglyMeasurable)
      (fun s hs ↦ Eventually.of_forall fun x ↦
        norm_mul_le_of_decay_growth hCu
          ((abs_sub _ _).trans (by linarith [(hbu₁ s ⟨hs.1, hs.2.trans htmem.2⟩ x).2.1,
            (hbu₂ s ⟨hs.1, hs.2.trans htmem.2⟩ x).2.1]))
          (hbp s hs x).1)
      hdom_p
      (Eventually.of_forall fun x ↦ (((sol₁.continuous_time_fields x).2.1.sub
        (sol₂.continuous_time_fields x).2.1).mul (bsol.continuous_time_fields x).1).continuousOn)
    ).add
    (continuousOn_of_dominated
      (fun s _ ↦ (((sol₁.contDiff_u s).continuous.sub (sol₂.contDiff_u s).continuous).mul
        (continuous_psit bsol s)).aestronglyMeasurable)
      (fun s hs ↦ Eventually.of_forall fun x ↦
        norm_mul_le_of_decay_growth hCu
          ((abs_sub _ _).trans (by linarith [(hbu₁ s ⟨hs.1, hs.2.trans htmem.2⟩ x).1,
            (hbu₂ s ⟨hs.1, hs.2.trans htmem.2⟩ x).1]))
          (hbp s hs x).2.1)
      hdom_p
      (Eventually.of_forall fun x ↦ (((sol₁.continuous_time_fields x).1.sub
        (sol₂.continuous_time_fields x).1).mul (bsol.continuous_time_fields x).2).continuousOn))
  have hΨ_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt Ψ (Ψ' s) s := fun s hs ↦ by
    have hs_icc' := Ioo_subset_Icc_self hs
    have hs_icc : s ∈ Icc t₀ t₁ := ⟨hs_icc'.1, hs_icc'.2.trans htmem.2⟩
    have hdom2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (2 * (Cu * Cp)) * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
      (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul _
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hs.1 hs.2)
      (F' := fun τ x ↦ (sol₁.ut τ x - sol₂.ut τ x) * bsol.psi τ x +
        (sol₁.u τ x - sol₂.u τ x) * bsol.psit τ x)
      (Eventually.of_forall fun τ ↦
        (((sol₁.contDiff_u τ).continuous.sub (sol₂.contDiff_u τ).continuous).mul
          (bsol.contDiff_psi τ).continuous).aestronglyMeasurable)
      (hdom_p.mono' (((sol₁.contDiff_u s).continuous.sub (sol₂.contDiff_u s).continuous).mul
        (bsol.contDiff_psi s).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ norm_mul_le_of_decay_growth hCu
          ((abs_sub _ _).trans (by linarith [(hbu₁ s hs_icc x).1, (hbu₂ s hs_icc x).1]))
          (hbp s hs_icc' x).1))
      ((((continuous_ut sol₁ s).sub (continuous_ut sol₂ s)).mul
        (bsol.contDiff_psi s).continuous).add
        (((sol₁.contDiff_u s).continuous.sub (sol₂.contDiff_u s).continuous).mul
          (continuous_psit bsol s))).aestronglyMeasurable
      (Eventually.of_forall fun x τ hτ ↦ by
        have hτ' := Ioo_subset_Icc_self hτ
        have hτ1 : τ ∈ Icc t₀ t₁ := ⟨hτ'.1, hτ'.2.trans htmem.2⟩
        have h1 := norm_mul_le_of_decay_growth hCu
          ((abs_sub (sol₁.ut τ x) (sol₂.ut τ x)).trans
            (by linarith [(hbu₁ τ hτ1 x).2.1, (hbu₂ τ hτ1 x).2.1])) (hbp τ hτ' x).1
        have h2 := norm_mul_le_of_decay_growth hCu
          ((abs_sub (sol₁.u τ x) (sol₂.u τ x)).trans
            (by linarith [(hbu₁ τ hτ1 x).1, (hbu₂ τ hτ1 x).1])) (hbp τ hτ' x).2.1
        exact (norm_add_le _ _).trans (by linarith))
      hdom2
      (Eventually.of_forall fun x τ hτ ↦ by
        have hτ1 : τ ∈ Ioo t₀ t₁ := ⟨hτ.1, lt_of_lt_of_le hτ.2 htmem.2⟩
        exact (((sol₁.hasDerivAt_u x hτ1).sub (sol₂.hasDerivAt_u x hτ1)).mul
          (bsol.hasDerivAt_psi x hτ)).congr_deriv (by dsimp only [Pi.sub_apply]))).2
    refine hd.congr_deriv (integral_add ?_ ?_)
    · exact hdom_p.mono' (((continuous_ut sol₁ s).sub (continuous_ut sol₂ s)).mul
        (bsol.contDiff_psi s).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ norm_mul_le_of_decay_growth hCu
          ((abs_sub _ _).trans (by linarith [(hbu₁ s hs_icc x).2.1, (hbu₂ s hs_icc x).2.1]))
          (hbp s hs_icc' x).1)
    · exact hdom_p.mono'
        (((sol₁.contDiff_u s).continuous.sub (sol₂.contDiff_u s).continuous).mul
          (continuous_psit bsol s)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ norm_mul_le_of_decay_growth hCu
          ((abs_sub _ _).trans (by linarith [(hbu₁ s hs_icc x).1, (hbu₂ s hs_icc x).1]))
          (hbp s hs_icc' x).2.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_gt.le hΨ_cont hΨ_deriv
    (hΨ'_cont.intervalIntegrable_of_Icc ht_gt.le)
  have hΨt : Ψ t = ∫ x, (sol₁.u t x - sol₂.u t x) * (japaneseBracket x * F x) := by
    simp only [Ψ, bsol.psi_term]
  set E := Real.exp ((d : ℝ) ^ 2 * (3 * Lam + C_A) * (t - t₀))
  have hΨ0 : Ψ t₀ ≤ E * ∫ x, japaneseBracket x * |g₁ x - g₂ x| := by
    have hΨ0_eq : Ψ t₀ = ∫ x, (g₁ x - g₂ x) * bsol.psi t₀ x := by
      simp only [Ψ, sol₁.u_init, sol₂.u_init]
    rw [hΨ0_eq]
    have hg_sub_abs : Integrable (fun x ↦ japaneseBracket x * |g₁ x - g₂ x|) volume := by
      have h1 : Integrable (fun x ↦ japaneseBracket x * g₁ x) volume := by
        have h0 := (sol₁.memParabolicInitialSpace_u (left_mem_Icc.2 ht.le)).1.1
        rw [show sol₁.u t₀ = g₁ from funext sol₁.u_init] at h0
        simpa [memWeightedL1_iff, Real.rpow_one] using h0
      have h2 : Integrable (fun x ↦ japaneseBracket x * g₂ x) volume := by
        have h0 := (sol₂.memParabolicInitialSpace_u (left_mem_Icc.2 ht.le)).1.1
        rw [show sol₂.u t₀ = g₂ from funext sol₂.u_init] at h0
        simpa [memWeightedL1_iff, Real.rpow_one] using h0
      refine (h1.sub h2).norm.congr (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x)]
    have hsub_int : Integrable (fun x ↦ (g₁ x - g₂ x) * bsol.psi t₀ x) volume := by
      have hg1_c : Continuous g₁ := by
        rw [show g₁ = sol₁.u t₀ from (funext sol₁.u_init).symm]
        exact (sol₁.contDiff_u t₀).continuous
      have hg2_c : Continuous g₂ := by
        rw [show g₂ = sol₂.u t₀ from (funext sol₂.u_init).symm]
        exact (sol₂.contDiff_u t₀).continuous
      exact hdom_p.mono' ((hg1_c.sub hg2_c).mul
        (bsol.contDiff_psi t₀).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          have h1 := (hbu₁ t₀ (left_mem_Icc.2 ht.le) x).1; rw [sol₁.u_init] at h1
          have h2 := (hbu₂ t₀ (left_mem_Icc.2 ht.le) x).1; rw [sol₂.u_init] at h2
          exact norm_mul_le_of_decay_growth hCu ((abs_sub _ _).trans (by linarith))
            (hbp t₀ (left_mem_Icc.2 ht_gt.le) x).1)
    calc ∫ x, (g₁ x - g₂ x) * bsol.psi t₀ x
        ≤ ∫ x, E * (japaneseBracket x * |g₁ x - g₂ x|) := by
          refine integral_mono hsub_int (hg_sub_abs.const_mul E) fun x ↦ ?_
          have hpsi := bsol.abs_psi_le hB hy₁K' hF_abs (left_mem_Icc.2 ht_gt.le) x
          simp only [mul_one] at hpsi
          have h1 :
              (g₁ x - g₂ x) * bsol.psi t₀ x ≤ |g₁ x - g₂ x| * |bsol.psi t₀ x| := by
            simpa [abs_mul] using le_abs_self ((g₁ x - g₂ x) * bsol.psi t₀ x)
          have h2 := mul_le_mul_of_nonneg_left hpsi (abs_nonneg (g₁ x - g₂ x))
          linarith
      _ = E * ∫ x, japaneseBracket x * |g₁ x - g₂ x| := integral_const_mul E _
  set C_B : ℝ := bernsteinConst d lam Lam C_A T
  have hCB : 0 ≤ C_B := bernsteinConst_nonneg d lam Lam C_A T
  have hCB_le : bernsteinConst d lam Lam C_A (t - t₀) ≤ C_B :=
    bernsteinConst_mono hB.lam_pos hLam0 hB.C_A_nonneg (sub_nonneg.mpr ht_gt.le)
      (by dsimp only [T]; linarith [htmem.2])
  have hΨ'_bound : ∀ s ∈ Ioo t₀ t,
      Ψ' s ≤ ((d : ℝ) * C_B * l1GradConst d lam Lam C_A T * Δ * M_g2) *
        (Real.sqrt (t - s) * Real.sqrt (s - t₀))⁻¹ := fun s hs ↦ by
    have hs_icc' := Ioo_subset_Icc_self hs
    have hs_icc : s ∈ Icc t₀ t₁ := ⟨hs_icc'.1, hs_icc'.2.trans htmem.2⟩
    have hy1s := hy₁K s hs_icc
    have hy2s := hy₂K s hs_icc
    dsimp only [Ψ']
    rw [diff_backward_pairing_eq hB hy₁K hy₂K sol₁ sol₂ ht_gt htmem.2 bsol hs]
    let a₁ := mollifyDiffusionEntry (mollifierBump d hε₁) (A (y₁ s))
    let a₂ := mollifyDiffusionEntry (mollifierBump d hε₂) (A (y₂ s))
    have hpt_ij : ∀ i j : Fin d,
        -(∫ x, partialDeriv i (bsol.psi s) x * (a₁ i j x - a₂ i j x) *
          partialDeriv j (sol₂.u s) x) ≤
        (Δ * (C_B / Real.sqrt (t - s))) *
          ∫ x, japaneseBracket x * |partialDeriv j (sol₂.u s) x| := fun i j ↦ by
      have hint_l : Integrable (fun x ↦ -(partialDeriv i (bsol.psi s) x *
          (a₁ i j x - a₂ i j x) * partialDeriv j (sol₂.u s) x)) volume :=
        ((hdom_p.const_mul Δ).mono'
          (((continuous_partialDeriv_of_contDiff (by simp) i (bsol.contDiff_psi s)).mul
            ((hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε₁) hy1s i j).continuous.sub
              (hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε₂)
                hy2s i j).continuous)).mul
            (sol₂.contDiff_partialDeriv_u j s).continuous).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            simp only [Pi.mul_apply, Pi.sub_apply, Real.norm_eq_abs, abs_mul]
            have hu2 : |partialDeriv j (sol₂.u s) x| ≤
                Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) :=
              ((hbu₂ s hs_icc x).2.2.1 j).trans (mul_le_mul_of_nonneg_right
                (le_add_of_nonneg_left hCu₁) (Real.rpow_nonneg (japaneseBracket_nonneg x) _))
            have h1 := mul_le_mul ((hbp s hs_icc' x).2.2.1 i) (hAdiff s hs_icc i j x)
              (abs_nonneg _) (mul_nonneg hCp (japaneseBracket_nonneg x))
            have h2 := mul_le_mul h1 hu2 (abs_nonneg _)
              (mul_nonneg (mul_nonneg hCp (japaneseBracket_nonneg x)) hΔ)
            have h3 : Cp * japaneseBracket x * Δ *
                (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) =
                Δ * (Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) := by
              rw [← bracket_mul_decay x]; ring
            linarith)).neg
      have hint_r : Integrable (fun x ↦ japaneseBracket x *
          |partialDeriv j (sol₂.u s) x|) volume :=
        hdom_u2.mono' (continuous_japaneseBracket.mul
          (sol₂.contDiff_partialDeriv_u j s).continuous.abs).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x), abs_abs]
            have h1 := mul_le_mul_of_nonneg_left
              ((hbu₂ s hs_icc x).2.2.1 j) (japaneseBracket_nonneg x)
            have h2 : japaneseBracket x * (Cu₂ * japaneseBracket x ^ (-((d : ℝ) + 3))) =
                Cu₂ * japaneseBracket x ^ (-((d : ℝ) + 2)) := by
              rw [← bracket_mul_decay x]; ring
            linarith)
      rw [← integral_neg]
      calc ∫ x, -(partialDeriv i (bsol.psi s) x * (a₁ i j x - a₂ i j x) *
              partialDeriv j (sol₂.u s) x)
          ≤ ∫ x, (Δ * (C_B / Real.sqrt (t - s))) *
              (japaneseBracket x * |partialDeriv j (sol₂.u s) x|) := by
            refine integral_mono hint_l (hint_r.const_mul _) fun x ↦ ?_
            have hpsi_bd := bsol.abs_partialDeriv_psi_le hB hy₁K' zero_le_one hF_abs
              ⟨hs.1.le, hs.2⟩ i x
            simp only [mul_one] at hpsi_bd
            have hpsi_bd2 : |partialDeriv i (bsol.psi s) x| ≤
                (C_B / Real.sqrt (t - s)) * japaneseBracket x :=
              hpsi_bd.trans (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hCB_le (Real.sqrt_nonneg _))
                (japaneseBracket_nonneg x))
            have h1 : -(partialDeriv i (bsol.psi s) x * (a₁ i j x - a₂ i j x) *
                partialDeriv j (sol₂.u s) x) ≤ |partialDeriv i (bsol.psi s) x| *
                |a₁ i j x - a₂ i j x| * |partialDeriv j (sol₂.u s) x| := by
              simpa [abs_mul] using neg_le_abs (partialDeriv i (bsol.psi s) x *
                (a₁ i j x - a₂ i j x) * partialDeriv j (sol₂.u s) x)
            have h2 := mul_le_mul hpsi_bd2 (hAdiff s hs_icc i j x) (abs_nonneg _)
              (mul_nonneg (div_nonneg hCB (Real.sqrt_nonneg _)) (japaneseBracket_nonneg x))
            have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (partialDeriv j (sol₂.u s) x))
            linarith
        _ = (Δ * (C_B / Real.sqrt (t - s))) *
              ∫ x, japaneseBracket x * |partialDeriv j (sol₂.u s) x| := integral_const_mul _ _
    have hgrad2 := sol₂.sum_integral_japaneseBracket_abs_partialDeriv_le hB hU_open hLy₂
      hy₂K hy₂Lip (t := s) ⟨hs.1, hs.2.le.trans htmem.2⟩
    have hc_nn : 0 ≤ (d : ℝ) * (Δ * (C_B / Real.sqrt (t - s))) :=
      mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hΔ (div_nonneg hCB (Real.sqrt_nonneg _)))
    calc -(∑ i : Fin d, ∑ j : Fin d, ∫ x, partialDeriv i (bsol.psi s) x *
            (a₁ i j x - a₂ i j x) * partialDeriv j (sol₂.u s) x)
        = ∑ i : Fin d, ∑ j : Fin d, -(∫ x, partialDeriv i (bsol.psi s) x *
            (a₁ i j x - a₂ i j x) * partialDeriv j (sol₂.u s) x) := by
          simp only [Finset.sum_neg_distrib]
      _ ≤ ∑ _i : Fin d, ∑ j : Fin d, (Δ * (C_B / Real.sqrt (t - s))) *
            ∫ x, japaneseBracket x * |partialDeriv j (sol₂.u s) x| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt_ij i j
      _ = ((d : ℝ) * (Δ * (C_B / Real.sqrt (t - s)))) *
            ∑ j : Fin d, ∫ x, japaneseBracket x * |partialDeriv j (sol₂.u s) x| := by
          simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
      _ ≤ ((d : ℝ) * (Δ * (C_B / Real.sqrt (t - s)))) *
            ((l1GradConst d lam Lam C_A T / Real.sqrt (s - t₀)) * M_g2) :=
          mul_le_mul_of_nonneg_left hgrad2 hc_nn
      _ = ((d : ℝ) * C_B * l1GradConst d lam Lam C_A T * Δ * M_g2) *
            (Real.sqrt (t - s) * Real.sqrt (s - t₀))⁻¹ := by rw [mul_inv]; ring
  have hint_Ψ' : ∫ s in t₀..t, Ψ' s ≤ l1StabilityConst d lam Lam C_A T * Δ * M_g2 := by
    have hcoeff_nn : 0 ≤ (d : ℝ) * C_B * l1GradConst d lam Lam C_A T * Δ * M_g2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hCB)
        (l1GradConst_nonneg d lam Lam C_A T)) hΔ) hMg2
    have h1 : ∫ s in t₀..t, Ψ' s ≤
        ((d : ℝ) * C_B * l1GradConst d lam Lam C_A T * Δ * M_g2) *
          ∫ s in t₀..t, (Real.sqrt (t - s) * Real.sqrt (s - t₀))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le ht_gt.le, intervalIntegral.integral_of_le ht_gt.le]
      have hIoo_ae : ∀ᵐ s ∂(volume.restrict (Ioc t₀ t)), s ∈ Ioo t₀ t := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by rw [ae_iff]; simp
        filter_upwards [hne] with s hs hmem
        exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
      refine setIntegral_mono_ae_restrict
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_gt.le).mp
          (hΨ'_cont.intervalIntegrable_of_Icc ht_gt.le))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_gt.le).mp
          ((intervalIntegrable_inv_sqrt_mul_sqrt ht_gt).const_mul _)) ?_
      filter_upwards [hIoo_ae] with s hs; exact hΨ'_bound s hs
    have h2 := mul_le_mul_of_nonneg_left (integral_inv_sqrt_mul_sqrt_le ht_gt) hcoeff_nn
    have h3 : (d : ℝ) * C_B * l1GradConst d lam Lam C_A T * Δ * M_g2 * 4 =
        l1StabilityConst d lam Lam C_A T * Δ * M_g2 := by
      rw [l1StabilityConst_apply]; dsimp only [C_B]; ring
    linarith
  rw [← hΨt]; linarith

end TwoCurveL1Stability

end

end PaperLib.Analysis.ParabolicCauchyRegularity
