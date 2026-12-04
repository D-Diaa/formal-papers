module

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.CausalConvolution
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Fractional Substantial Calculus and Unilateral Laplace Transforms

Develops the Riemann–Liouville and Caputo fractional substantial calculus with an arbitrary
complex tempering parameter $\lambda \in \mathbb{C}$, built on
`PaperLib.Analysis.SpecialFunctions.RiemannLiouville` (anchor $a = 0$) and
`PaleyWiener.oneSidedLaplace` (`PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic`).

## Main declarations

- `MeasureTheory.riemannLiouvilleSubstantialIntegral`: tempered Riemann–Liouville integral, with
  kernel integral representation, linearity, semigroup laws, and exponential-power evaluations.
- `MeasureTheory.riemannLiouvilleSubstantialDeriv`,
  `MeasureTheory.riemannLiouvilleSubstantialDerivConj`: direct and conjugated substantial
  derivatives, equivalence, and `exists_not_riemannLiouvilleSubstantialDeriv_eq_conj`.
- `MeasureTheory.caputoSubstantialDeriv`: Caputo substantial derivative, Caputo–RL relations,
  counterexample `exists_not_caputoDeriv_eq_riemannLiouvilleDeriv_sub`, and inversion theorems.
- `MeasureTheory.oneSidedLaplace_rpow_sub_one`, `MeasureTheory.oneSidedLaplace_exp_neg_mul`,
  `MeasureTheory.oneSidedLaplace_causalConv`, `MeasureTheory.oneSidedLaplace_deriv_of_tendsto`,
  Laplace transforms of fractional substantial operators, and half-plane sharpness counterexample
  `MeasureTheory.exists_not_oneSidedLaplace_riemannLiouvilleSubstantialIntegral_of_re_nonpos`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  simpa [mul_comm, mul_one] using (Complex.ofRealCLM.hasDerivAt.const_mul c).cexp

private lemma continuous_cexp_mul_ofReal (c : ℂ) :
    Continuous (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma contDiff_cexp_mul_ofReal {n : WithTop ℕ∞} (c : ℂ) :
    ContDiff ℝ n (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma cexp_mul_cexp_neg (c : ℂ) (t : ℝ) :
    Complex.exp (c * (t : ℂ)) * Complex.exp (-c * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero

private lemma cexp_neg_mul_cexp (c : ℂ) (t : ℝ) :
    Complex.exp (-c * (t : ℂ)) * Complex.exp (c * (t : ℂ)) = 1 := by
  rw [mul_comm]; exact cexp_mul_cexp_neg c t

private lemma exp_mul_exp_neg_mul_fn (lam : ℂ) (f : ℝ → ℂ) :
    (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * (Complex.exp (-lam * (s : ℂ)) * f s)) = f :=
  funext fun s ↦ by rw [← mul_assoc, cexp_mul_cexp_neg, one_mul]

private lemma exp_mul_zero_fn (lam : ℂ) :
    (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * (0 : ℝ → ℂ) s) = 0 := funext fun _ ↦ mul_zero _

private lemma riemannLiouvilleIntegral_complex_smul (μ : ℝ) (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    riemannLiouvilleIntegral μ 0 (c • f) t = c * riemannLiouvilleIntegral μ 0 f t := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring

private lemma riemannLiouvilleIntegral_ofReal (μ a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    riemannLiouvilleIntegral μ a (fun s ↦ (f s : ℂ)) t =
      ((riemannLiouvilleIntegral μ a f t : ℝ) : ℂ) := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [Complex.real_smul, smul_eq_mul]

private lemma riemannLiouvilleIntegral_rpow_complex {μ β t : ℝ} (hμ : 0 < μ) (hβ : -1 < β)
    (ht : 0 < t) (c : ℂ) : riemannLiouvilleIntegral μ 0 (fun s ↦ ((s ^ β : ℝ) : ℂ) * c) t =
      (Real.Gamma (β + 1) / Real.Gamma (μ + β + 1) * t ^ (μ + β)) • c := by
  have hreal := riemannLiouvilleIntegral_sub_rpow (a := 0) hμ hβ ht
  simp only [sub_zero] at hreal
  rw [show (fun s : ℝ ↦ ((s ^ β : ℝ) : ℂ) * c) = c • fun s : ℝ ↦ ((s ^ β : ℝ) : ℂ) from
      funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
    riemannLiouvilleIntegral_complex_smul, riemannLiouvilleIntegral_ofReal, hreal,
    Complex.real_smul]; ring

private lemma rlIntegral_exp_mul_rpow_sub_one {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (lam c : ℂ) : riemannLiouvilleIntegral (1 - α) 0 (fun u ↦ Complex.exp (lam * (u : ℂ)) *
      (Complex.exp (-lam * (u : ℂ)) * (((u ^ (α - 1) : ℝ) : ℂ) * c))) s = Real.Gamma α • c := by
  rw [exp_mul_exp_neg_mul_fn lam (fun u ↦ ((u ^ (α - 1) : ℝ) : ℂ) * c),
    riemannLiouvilleIntegral_rpow_complex (by linarith) (by linarith) hs c,
    show α - 1 + 1 = α by ring, show 1 - α + (α - 1) + 1 = 1 by ring,
    show 1 - α + (α - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one]

private lemma riemannLiouvilleIntegral_comp_of_intervalIntegrable {μ ν b t : ℝ} {f : ℝ → ℂ}
    (hμ : 0 < μ) (hν : 0 < ν) (hμν : 1 ≤ μ + ν) (hf : IntervalIntegrable f volume 0 b)
    (ht : t ∈ Icc 0 b) : riemannLiouvilleIntegral μ 0 (riemannLiouvilleIntegral ν 0 f) t =
      riemannLiouvilleIntegral (μ + ν) 0 f t := by
  have h := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
    (ρ := 1) (ω := 0) (γ := 0) (σ := 0) one_pos hμ hν hμν hf ht
  have hfn : prabhakarIntegral 1 ν 0 0 0 f = riemannLiouvilleIntegral ν 0 f :=
    funext (prabhakarIntegral_zero_gamma 1 ν 0 0 f)
  rwa [add_zero, prabhakarIntegral_zero_gamma, prabhakarIntegral_zero_gamma, hfn] at h

private lemma differentiableAt_riemannLiouvilleIntegral_of_contDiffOn (α : ℝ) {b t : ℝ}
    {f : ℝ → ℂ} (hα : 0 < α) (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    DifferentiableAt ℝ (riemannLiouvilleIntegral α 0 f) t := by
  have hb : 0 < b := ht.1.trans ht.2
  let g : ℝ → ℂ := derivWithin f (Icc 0 b)
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl
  have hg_int : ∀ y ∈ Icc 0 b, ∫ s in Ioo 0 y, g s = f y - f 0 := fun y hy ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le hy.2)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
    exact intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hf.mono (Icc_subset_Icc_right hy.2)) hy.1
  have hIg : ContinuousOn (riemannLiouvilleIntegral α 0 g) (Icc 0 b) :=
    continuousOn_riemannLiouvilleIntegral hα hb.le hg_cont
  have hev : riemannLiouvilleIntegral α 0 f =ᶠ[𝓝 t] fun y ↦
      (y ^ α / Real.Gamma (α + 1)) • f 0 + ∫ s in (0 : ℝ)..y, riemannLiouvilleIntegral α 0 g s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [riemannLiouvilleIntegral_congr (g := (fun _ ↦ f 0) + riemannLiouvilleIntegral 1 0 g)
        fun s hs ↦ by
          simp [riemannLiouvilleIntegral_one, hg_int s ⟨hs.1.le, hs.2.le.trans hy.2.le⟩],
      riemannLiouvilleIntegral_add (ContinuousOn.riemannLiouvilleIntegrable hα continuousOn_const)
        (ContinuousOn.riemannLiouvilleIntegrable hα ((continuousOn_riemannLiouvilleIntegral one_pos
          hb.le hg_cont).mono (Icc_subset_Icc_right hy.2.le))),
      riemannLiouvilleIntegral_const hα hy.1.le (f 0), sub_zero,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral hα one_pos hg_cont (Ioo_subset_Icc_self hy),
      add_comm α 1,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hα hg_cont
        (Ioo_subset_Icc_self hy),
      riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
      integral_Ioc_eq_integral_Ioo]
  exact ((((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.1.ne')).div_const _).smul_const
    (f 0)).differentiableAt.add (intervalIntegral.integral_hasDerivAt_right
      ((hIg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ⟨Ioo 0 b, Ioo_mem_nhds ht.1 ht.2,
        (hIg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      ((hIg t (Ioo_subset_Icc_self ht)).continuousAt
        (Icc_mem_nhds ht.1 ht.2))).differentiableAt).congr_of_eventuallyEq hev

/-! ### Riemann–Liouville Fractional Substantial Integral -/

/-- Tempered Riemann–Liouville fractional substantial integral at anchor $0$. -/
noncomputable def riemannLiouvilleSubstantialIntegral (μ : ℝ) (lam : ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-lam * (t : ℂ)) *
    riemannLiouvilleIntegral μ 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s) t

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleSubstantialIntegral`. -/
lemma riemannLiouvilleSubstantialIntegral_def (μ : ℝ) (lam : ℂ) (g : ℝ → ℂ) (t : ℝ) :
    riemannLiouvilleSubstantialIntegral μ lam g t = Complex.exp (-lam * (t : ℂ)) *
      riemannLiouvilleIntegral μ 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s) t := rfl

private lemma exp_mul_substantialIntegral_fn (μ : ℝ) (lam : ℂ) (g : ℝ → ℂ) :
    (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * riemannLiouvilleSubstantialIntegral μ lam g s) =
      riemannLiouvilleIntegral μ 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s) :=
  funext fun s ↦ by
    rw [riemannLiouvilleSubstantialIntegral_def, ← mul_assoc, cexp_mul_cexp_neg, one_mul]

/-- Explicit kernel integral representation of `riemannLiouvilleSubstantialIntegral`. -/
theorem riemannLiouvilleSubstantialIntegral_eq_integral (μ : ℝ) (lam : ℂ) (g : ℝ → ℂ) (t : ℝ) :
    riemannLiouvilleSubstantialIntegral μ lam g t = (Real.Gamma μ : ℂ)⁻¹ * ∫ s in Ioo 0 t,
      (((t - s) ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-lam * ((t - s : ℝ) : ℂ)) * g s := by
  rw [riemannLiouvilleSubstantialIntegral_def, riemannLiouvilleIntegral_def,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  have hexp : Complex.exp (-lam * ((t - s : ℝ) : ℂ)) =
      Complex.exp (-lam * (t : ℂ)) * Complex.exp (lam * (s : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [Complex.real_smul, Complex.ofReal_div, hexp]; ring

/-- Whenever $t \le 0$, `riemannLiouvilleSubstantialIntegral μ lam g t = 0`. -/
@[grind =] theorem riemannLiouvilleSubstantialIntegral_of_le {μ t : ℝ} (ht : t ≤ 0)
    (lam : ℂ) (g : ℝ → ℂ) : riemannLiouvilleSubstantialIntegral μ lam g t = 0 := by
  rw [riemannLiouvilleSubstantialIntegral_def, riemannLiouvilleIntegral_of_le ht, mul_zero]

@[simp, grind =] theorem riemannLiouvilleSubstantialIntegral_at_zero (μ : ℝ) (lam : ℂ)
    (g : ℝ → ℂ) : riemannLiouvilleSubstantialIntegral μ lam g 0 = 0 :=
  riemannLiouvilleSubstantialIntegral_of_le le_rfl lam g

@[simp, grind =] theorem riemannLiouvilleSubstantialIntegral_zero (μ : ℝ) (lam : ℂ) (t : ℝ) :
    riemannLiouvilleSubstantialIntegral μ lam 0 t = 0 := by
  rw [riemannLiouvilleSubstantialIntegral_def, exp_mul_zero_fn, riemannLiouvilleIntegral_zero,
    mul_zero]

@[simp, grind =] theorem riemannLiouvilleSubstantialIntegral_smul (μ : ℝ) (lam c : ℂ)
    (g : ℝ → ℂ) (t : ℝ) : riemannLiouvilleSubstantialIntegral μ lam (c • g) t =
      c * riemannLiouvilleSubstantialIntegral μ lam g t := by
  rw [riemannLiouvilleSubstantialIntegral_def, riemannLiouvilleSubstantialIntegral_def,
    show (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * (c • g) s) =
      c • fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g s from
        funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
    riemannLiouvilleIntegral_complex_smul]; ring

@[simp, grind =] theorem riemannLiouvilleSubstantialIntegral_neg (μ : ℝ) (lam : ℂ)
    (g : ℝ → ℂ) (t : ℝ) : riemannLiouvilleSubstantialIntegral μ lam (-g) t =
      -riemannLiouvilleSubstantialIntegral μ lam g t := by
  simpa using riemannLiouvilleSubstantialIntegral_smul μ lam (-1 : ℂ) g t

/-- Additivity of `riemannLiouvilleSubstantialIntegral` on integrable functions. -/
theorem riemannLiouvilleSubstantialIntegral_add {μ t : ℝ} {lam : ℂ} {g₁ g₂ : ℝ → ℂ}
    (h₁ : RiemannLiouvilleIntegrable μ 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g₁ s) t)
    (h₂ : RiemannLiouvilleIntegrable μ 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g₂ s) t) :
    riemannLiouvilleSubstantialIntegral μ lam (g₁ + g₂) t =
      riemannLiouvilleSubstantialIntegral μ lam g₁ t +
        riemannLiouvilleSubstantialIntegral μ lam g₂ t := by
  rw [riemannLiouvilleSubstantialIntegral_def, riemannLiouvilleSubstantialIntegral_def,
    riemannLiouvilleSubstantialIntegral_def,
    show (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * (g₁ + g₂) s) =
      (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g₁ s) +
        (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g₂ s) from funext fun _ ↦ mul_add ..,
    riemannLiouvilleIntegral_add h₁ h₂, mul_add]

/-- Subtractivity of `riemannLiouvilleSubstantialIntegral` on integrable functions. -/
theorem riemannLiouvilleSubstantialIntegral_sub {μ t : ℝ} {lam : ℂ} {g₁ g₂ : ℝ → ℂ}
    (h₁ : RiemannLiouvilleIntegrable μ 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g₁ s) t)
    (h₂ : RiemannLiouvilleIntegrable μ 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g₂ s) t) :
    riemannLiouvilleSubstantialIntegral μ lam (g₁ - g₂) t =
      riemannLiouvilleSubstantialIntegral μ lam g₁ t -
        riemannLiouvilleSubstantialIntegral μ lam g₂ t := by
  rw [sub_eq_add_neg, riemannLiouvilleSubstantialIntegral_add h₁ (by
      simpa [show (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * (-g₂) s) =
        -(fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g₂ s) from funext fun _ ↦ by simp]
        using h₂.neg),
    riemannLiouvilleSubstantialIntegral_neg, ← sub_eq_add_neg]

/-- Congruence of `riemannLiouvilleSubstantialIntegral` on `Set.Ioo 0 t`. -/
theorem riemannLiouvilleSubstantialIntegral_congr {μ t : ℝ} {lam : ℂ} {g₁ g₂ : ℝ → ℂ}
    (h : EqOn g₁ g₂ (Ioo 0 t)) : riemannLiouvilleSubstantialIntegral μ lam g₁ t =
      riemannLiouvilleSubstantialIntegral μ lam g₂ t := by
  rw [riemannLiouvilleSubstantialIntegral_def, riemannLiouvilleSubstantialIntegral_def]
  congr 1; exact riemannLiouvilleIntegral_congr fun s hs ↦ by rw [h hs]

/-- At $\lambda = 0$, the substantial integral reduces to `riemannLiouvilleIntegral`. -/
@[simp, grind =] theorem riemannLiouvilleSubstantialIntegral_lam_zero (μ : ℝ) (g : ℝ → ℂ)
    (t : ℝ) : riemannLiouvilleSubstantialIntegral μ 0 g t = riemannLiouvilleIntegral μ 0 g t := by
  simp [riemannLiouvilleSubstantialIntegral_def]

/-- **Semigroup property of `riemannLiouvilleSubstantialIntegral`** on continuous functions. -/
theorem riemannLiouvilleSubstantialIntegral_comp {μ ν b t : ℝ} {lam : ℂ} {g : ℝ → ℂ}
    (hμ : 0 < μ) (hν : 0 < ν) (hg : ContinuousOn g (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    riemannLiouvilleSubstantialIntegral μ lam (riemannLiouvilleSubstantialIntegral ν lam g) t =
      riemannLiouvilleSubstantialIntegral (μ + ν) lam g t := by
  rw [riemannLiouvilleSubstantialIntegral_def, riemannLiouvilleSubstantialIntegral_def,
    exp_mul_substantialIntegral_fn]
  congr 1; exact riemannLiouvilleIntegral_riemannLiouvilleIntegral hμ hν
    ((continuous_cexp_mul_ofReal lam).continuousOn.mul hg) ht

/-- **Semigroup property** for `IntervalIntegrable` functions when $\mu + \nu \ge 1$. -/
theorem riemannLiouvilleSubstantialIntegral_comp_of_intervalIntegrable {μ ν b t : ℝ} {lam : ℂ}
    {g : ℝ → ℂ} (hμ : 0 < μ) (hν : 0 < ν) (hμν : 1 ≤ μ + ν)
    (hg : IntervalIntegrable g volume 0 b) (ht : t ∈ Icc 0 b) :
    riemannLiouvilleSubstantialIntegral μ lam (riemannLiouvilleSubstantialIntegral ν lam g) t =
      riemannLiouvilleSubstantialIntegral (μ + ν) lam g t := by
  rw [riemannLiouvilleSubstantialIntegral_def, riemannLiouvilleSubstantialIntegral_def,
    exp_mul_substantialIntegral_fn]
  congr 1; exact riemannLiouvilleIntegral_comp_of_intervalIntegrable hμ hν hμν
    (hg.continuousOn_mul (continuous_cexp_mul_ofReal lam).continuousOn) ht

/-- Evaluation of `riemannLiouvilleSubstantialIntegral` on $s \mapsto \mathrm{e}^{-\lambda s} c$. -/
theorem riemannLiouvilleSubstantialIntegral_exp_neg_mul {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t)
    (lam c : ℂ) : riemannLiouvilleSubstantialIntegral μ lam
      (fun s ↦ Complex.exp (-lam * (s : ℂ)) * c) t =
      (t ^ μ / Real.Gamma (μ + 1)) • (Complex.exp (-lam * (t : ℂ)) * c) := by
  rw [riemannLiouvilleSubstantialIntegral_def, exp_mul_exp_neg_mul_fn lam (fun _ ↦ c),
    riemannLiouvilleIntegral_const hμ ht c, sub_zero]
  simp only [Complex.real_smul]; ring

/-- Beta power rule for `riemannLiouvilleSubstantialIntegral` on
$s \mapsto \mathrm{e}^{-\lambda s} s^\beta c$ ($\mu > 0$, $\beta > -1$, $t > 0$). -/
theorem riemannLiouvilleSubstantialIntegral_exp_neg_mul_rpow {μ β t : ℝ} (hμ : 0 < μ) (hβ : -1 < β)
    (ht : 0 < t) (lam c : ℂ) : riemannLiouvilleSubstantialIntegral μ lam
      (fun s ↦ Complex.exp (-lam * (s : ℂ)) * (((s ^ β : ℝ) : ℂ) * c)) t =
      (Real.Gamma (β + 1) / Real.Gamma (μ + β + 1) * t ^ (μ + β)) •
        (Complex.exp (-lam * (t : ℂ)) * c) := by
  rw [riemannLiouvilleSubstantialIntegral_def,
    exp_mul_exp_neg_mul_fn lam (fun s ↦ ((s ^ β : ℝ) : ℂ) * c),
    riemannLiouvilleIntegral_rpow_complex hμ hβ ht c]
  simp only [Complex.real_smul]; ring

/-! ### Riemann–Liouville Fractional Substantial Derivative -/

/-- Direct Riemann–Liouville fractional substantial derivative
$(\partial_t + \lambda) \, {}_0 I_t^{1 - \nu, \lambda} g(t)$. -/
noncomputable def riemannLiouvilleSubstantialDeriv (ν : ℝ) (lam : ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (riemannLiouvilleSubstantialIntegral (1 - ν) lam g) t +
    lam * riemannLiouvilleSubstantialIntegral (1 - ν) lam g t

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleSubstantialDeriv`. -/
lemma riemannLiouvilleSubstantialDeriv_def (ν : ℝ) (lam : ℂ) (g : ℝ → ℂ) (t : ℝ) :
    riemannLiouvilleSubstantialDeriv ν lam g t =
      deriv (riemannLiouvilleSubstantialIntegral (1 - ν) lam g) t +
        lam * riemannLiouvilleSubstantialIntegral (1 - ν) lam g t := rfl

/-- Conjugated Riemann–Liouville fractional substantial derivative
$\mathrm{e}^{-\lambda t} D_{0^+}^\nu(\mathrm{e}^{\lambda \cdot} g)(t)$. -/
noncomputable def riemannLiouvilleSubstantialDerivConj (ν : ℝ) (lam : ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-lam * (t : ℂ)) *
    riemannLiouvilleDeriv ν 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s) t

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleSubstantialDerivConj`. -/
lemma riemannLiouvilleSubstantialDerivConj_def (ν : ℝ) (lam : ℂ) (g : ℝ → ℂ) (t : ℝ) :
    riemannLiouvilleSubstantialDerivConj ν lam g t = Complex.exp (-lam * (t : ℂ)) *
      riemannLiouvilleDeriv ν 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s) t := rfl

@[simp, grind =] theorem riemannLiouvilleSubstantialDeriv_zero (ν : ℝ) (lam : ℂ) (t : ℝ) :
    riemannLiouvilleSubstantialDeriv ν lam 0 t = 0 := by
  rw [riemannLiouvilleSubstantialDeriv_def,
    show riemannLiouvilleSubstantialIntegral (1 - ν) lam 0 = fun _ ↦ 0 from
      funext (riemannLiouvilleSubstantialIntegral_zero (1 - ν) lam),
    deriv_const, mul_zero, add_zero]

@[simp, grind =] theorem riemannLiouvilleSubstantialDerivConj_zero (ν : ℝ) (lam : ℂ) (t : ℝ) :
    riemannLiouvilleSubstantialDerivConj ν lam 0 t = 0 := by
  rw [riemannLiouvilleSubstantialDerivConj_def, riemannLiouvilleDeriv_def, exp_mul_zero_fn,
    show riemannLiouvilleIntegral (1 - ν) 0 (0 : ℝ → ℂ) = fun _ ↦ 0 from
      funext (riemannLiouvilleIntegral_zero (1 - ν) 0), deriv_const, mul_zero]

@[simp, grind =] theorem riemannLiouvilleSubstantialDeriv_lam_zero (ν : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    riemannLiouvilleSubstantialDeriv ν 0 g t = riemannLiouvilleDeriv ν 0 g t := by
  rw [riemannLiouvilleSubstantialDeriv_def, zero_mul, add_zero, riemannLiouvilleDeriv_def]
  congr 1; ext s; exact riemannLiouvilleSubstantialIntegral_lam_zero (1 - ν) g s

@[simp, grind =] theorem riemannLiouvilleSubstantialDerivConj_lam_zero (ν : ℝ) (g : ℝ → ℂ)
    (t : ℝ) : riemannLiouvilleSubstantialDerivConj ν 0 g t = riemannLiouvilleDeriv ν 0 g t := by
  simp [riemannLiouvilleSubstantialDerivConj_def]

@[simp, grind =] theorem riemannLiouvilleSubstantialDeriv_smul (ν : ℝ) (lam c : ℂ)
    (g : ℝ → ℂ) (t : ℝ) : riemannLiouvilleSubstantialDeriv ν lam (c • g) t =
      c * riemannLiouvilleSubstantialDeriv ν lam g t := by
  rw [riemannLiouvilleSubstantialDeriv_def, riemannLiouvilleSubstantialDeriv_def,
    show riemannLiouvilleSubstantialIntegral (1 - ν) lam (c • g) =
      fun s : ℝ ↦ c * riemannLiouvilleSubstantialIntegral (1 - ν) lam g s from
        funext (riemannLiouvilleSubstantialIntegral_smul (1 - ν) lam c g),
    deriv_const_mul_field]; ring

@[simp, grind =] theorem riemannLiouvilleSubstantialDerivConj_smul (ν : ℝ) (lam c : ℂ)
    (g : ℝ → ℂ) (t : ℝ) : riemannLiouvilleSubstantialDerivConj ν lam (c • g) t =
      c * riemannLiouvilleSubstantialDerivConj ν lam g t := by
  rw [riemannLiouvilleSubstantialDerivConj_def, riemannLiouvilleSubstantialDerivConj_def,
    riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def,
    show riemannLiouvilleIntegral (1 - ν) 0 (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * (c • g) s) =
      fun s : ℝ ↦ c * riemannLiouvilleIntegral (1 - ν) 0
        (fun u ↦ Complex.exp (lam * (u : ℂ)) * g u) s from funext fun s ↦ by
        rw [← riemannLiouvilleIntegral_complex_smul]; congr 1; ext; simp [smul_eq_mul]; ring,
    deriv_const_mul_field]; ring

/-- **Equivalence of direct and conjugated substantial derivatives** under differentiability. -/
theorem riemannLiouvilleSubstantialDeriv_eq_conj {ν t : ℝ} {lam : ℂ} {g : ℝ → ℂ}
    (hdiff : DifferentiableAt ℝ
      (riemannLiouvilleIntegral (1 - ν) 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s)) t) :
    riemannLiouvilleSubstantialDeriv ν lam g t =
      riemannLiouvilleSubstantialDerivConj ν lam g t := by
  rw [riemannLiouvilleSubstantialDeriv_def, riemannLiouvilleSubstantialDerivConj_def,
    riemannLiouvilleDeriv_def, show riemannLiouvilleSubstantialIntegral (1 - ν) lam g =
      (fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ))) *
        riemannLiouvilleIntegral (1 - ν) 0 (fun u ↦ Complex.exp (lam * (u : ℂ)) * g u) from
      funext (riemannLiouvilleSubstantialIntegral_def (1 - ν) lam g),
    ((hasDerivAt_cexp_mul_ofReal (-lam) t).mul hdiff.hasDerivAt).deriv]
  simp only [Pi.mul_apply]; ring

/-- **Sharpness counterexample**: without differentiability of the conjugated fractional integral,
`riemannLiouvilleSubstantialDeriv` and `riemannLiouvilleSubstantialDerivConj` can disagree. -/
theorem exists_not_riemannLiouvilleSubstantialDeriv_eq_conj :
    ∃ (ν t : ℝ) (lam : ℂ) (g : ℝ → ℂ), 0 < ν ∧ ν < 1 ∧ 0 < t ∧
      riemannLiouvilleSubstantialDeriv ν lam g t ≠
        riemannLiouvilleSubstantialDerivConj ν lam g t := by
  let hR₁ : ℝ → ℝ := fun u ↦ (u - 0) ^ (-(2⁻¹ : ℝ))
  let hR₂ : ℝ → ℝ := fun u ↦ if 1 < u then (u - 1) ^ (-(2⁻¹ : ℝ)) else 0
  let g : ℝ → ℂ := fun u ↦ Complex.exp (-(u : ℂ)) * (((hR₁ + hR₂) u : ℝ) : ℂ)
  refine ⟨2⁻¹, 1, 1, g, by norm_num, by norm_num, zero_lt_one, ?_⟩
  have hG_pos : 0 < Real.Gamma 2⁻¹ := Real.Gamma_pos_of_pos (by norm_num)
  have hconj : (fun s : ℝ ↦ Complex.exp ((1 : ℂ) * (s : ℂ)) * g s) =
      fun s : ℝ ↦ (((hR₁ + hR₂) s : ℝ) : ℂ) := funext fun s ↦ by
    dsimp [g]; rw [one_mul, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_mul]
  have hbeta : ∀ a s : ℝ, a < s →
      riemannLiouvilleIntegral 2⁻¹ a (fun u ↦ (u - a) ^ (-(2⁻¹ : ℝ))) s = Real.Gamma 2⁻¹ :=
    fun a s has ↦ by
      rw [riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) has,
        show -(2⁻¹ : ℝ) + 1 = 2⁻¹ by ring, show (2⁻¹ : ℝ) + -2⁻¹ + 1 = 1 by ring,
        show (2⁻¹ : ℝ) + -2⁻¹ = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one]
  have hI₂_one : riemannLiouvilleIntegral 2⁻¹ 0 (hR₁ + hR₂) 1 = Real.Gamma 2⁻¹ := by
    rw [riemannLiouvilleIntegral_congr (g := hR₁) fun u hu ↦ by simp [hR₂, not_lt.mpr hu.2.le],
      hbeta 0 1 zero_lt_one]
  have hI₂_gt : ∀ s > 1, riemannLiouvilleIntegral 2⁻¹ 0 (hR₁ + hR₂) s = 2 * Real.Gamma 2⁻¹ :=
      fun s hs ↦ by
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hval₂ : riemannLiouvilleIntegral 2⁻¹ 0 hR₂ s = Real.Gamma 2⁻¹ := by
      rw [riemannLiouvilleIntegral_def, setIntegral_congr_fun measurableSet_Ioo
          (g := (Ioo 1 s).indicator fun u : ℝ ↦
            ((s - u) ^ (2⁻¹ - 1 : ℝ) / Real.Gamma 2⁻¹) • (u - 1) ^ (-(2⁻¹ : ℝ))) fun u hu ↦ by
            by_cases hu1 : 1 < u
            · rw [indicator_of_mem (show u ∈ Ioo 1 s from ⟨hu1, hu.2⟩)]; simp [hR₂, hu1]
            · rw [indicator_of_notMem (fun h : u ∈ Ioo 1 s ↦ hu1 h.1)]; simp [hR₂, hu1],
        setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo zero_le_one le_rfl), ← riemannLiouvilleIntegral_def,
        hbeta 1 s hs]
    rw [riemannLiouvilleIntegral_add
      (Integrable.of_integral_ne_zero (by
        rw [← riemannLiouvilleIntegral_def, hbeta 0 s hs0]; positivity))
      (Integrable.of_integral_ne_zero (by rw [← riemannLiouvilleIntegral_def, hval₂]; positivity)),
      hbeta 0 s hs0, hval₂]; ring
  let J : ℝ → ℂ := riemannLiouvilleIntegral 2⁻¹ 0 fun s ↦ (((hR₁ + hR₂) s : ℝ) : ℂ)
  have hJ_eq : ∀ s, J s = ((riemannLiouvilleIntegral 2⁻¹ 0 (hR₁ + hR₂) s : ℝ) : ℂ) :=
    riemannLiouvilleIntegral_ofReal 2⁻¹ 0 (hR₁ + hR₂)
  have hJ_not_cont : ¬ ContinuousAt J 1 := fun hcont ↦ by
    have ht2 : Tendsto J (𝓝[>] 1) (𝓝 ((2 * Real.Gamma 2⁻¹ : ℝ) : ℂ)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s); rw [hJ_eq s, hI₂_gt s hs])
    have heq := tendsto_nhds_unique hcont.continuousWithinAt.tendsto ht2
    rw [hJ_eq 1, hI₂_one] at heq; linarith [Complex.ofReal_injective heq]
  have hsub_eq : riemannLiouvilleSubstantialIntegral (1 - 2⁻¹) 1 g =
      fun s : ℝ ↦ Complex.exp (-(s : ℂ)) * J s := funext fun s ↦ by
    rw [riemannLiouvilleSubstantialIntegral_def, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
      neg_one_mul, hconj]
  have hsub_not_diff : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ Complex.exp (-(s : ℂ)) * J s) 1 :=
      fun hd ↦ hJ_not_cont <|
    ((Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.mul hd.continuousAt).congr
      (Eventually.of_forall fun s ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, ← mul_assoc, ← Complex.exp_add,
          add_neg_cancel, Complex.exp_zero, one_mul])
  rw [riemannLiouvilleSubstantialDeriv_def, riemannLiouvilleSubstantialDerivConj_def,
    riemannLiouvilleDeriv_def, show deriv (riemannLiouvilleSubstantialIntegral (1 - 2⁻¹) 1 g) 1 = 0
      by rw [hsub_eq]; exact deriv_zero_of_not_differentiableAt hsub_not_diff,
    riemannLiouvilleSubstantialIntegral_def, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, hconj,
    deriv_zero_of_not_differentiableAt
      (fun hd : DifferentiableAt ℝ J 1 ↦ hJ_not_cont hd.continuousAt),
    zero_add, mul_zero, one_mul, neg_one_mul, riemannLiouvilleIntegral_ofReal 2⁻¹ 0 (hR₁ + hR₂) 1,
    hI₂_one]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hG_pos.ne')

private lemma hasDerivAt_riemannLiouvilleIntegral_const {ν t : ℝ} (hν : ν < 1) (ht : 0 < t)
    (c : ℂ) : HasDerivAt (riemannLiouvilleIntegral (1 - ν) 0 (fun _ : ℝ ↦ c))
      ((t ^ (-ν) / Real.Gamma (1 - ν)) • c) t := by
  have hev : riemannLiouvilleIntegral (1 - ν) 0 (fun _ : ℝ ↦ c) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (s ^ (1 - ν) / Real.Gamma (1 - ν + 1)) • c := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simpa [sub_zero] using riemannLiouvilleIntegral_const (by linarith) (mem_Ioi.mp hs).le c
  have h1ν : (1 : ℝ) - ν ≠ 0 := by linarith
  have hG : (Real.Gamma (1 - ν)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine ((((Real.hasDerivAt_rpow_const (p := 1 - ν) (Or.inl ht.ne')).div_const _).congr_deriv ?_
    ).smul_const c).congr_of_eventuallyEq hev
  rw [Real.Gamma_add_one h1ν, show 1 - ν - 1 = -ν by ring]; field_simp [h1ν, hG]

/-- Evaluation of `riemannLiouvilleSubstantialDerivConj` on $\mathrm{e}^{-\lambda \cdot} c$. -/
theorem riemannLiouvilleSubstantialDerivConj_exp_neg_mul {ν t : ℝ} (hν : ν < 1) (ht : 0 < t)
    (lam c : ℂ) : riemannLiouvilleSubstantialDerivConj ν lam
      (fun s ↦ Complex.exp (-lam * (s : ℂ)) * c) t =
      (t ^ (-ν) / Real.Gamma (1 - ν)) • (Complex.exp (-lam * (t : ℂ)) * c) := by
  rw [riemannLiouvilleSubstantialDerivConj_def, riemannLiouvilleDeriv_def,
    exp_mul_exp_neg_mul_fn lam (fun _ ↦ c),
    (hasDerivAt_riemannLiouvilleIntegral_const hν ht c).deriv]
  simp only [Complex.real_smul]; ring

/-- Unconditional evaluation of `riemannLiouvilleSubstantialDeriv` on
$s \mapsto \mathrm{e}^{-\lambda s} c$ ($\nu < 1$, $t > 0$). -/
theorem riemannLiouvilleSubstantialDeriv_exp_neg_mul {ν t : ℝ} (hν : ν < 1) (ht : 0 < t)
    (lam c : ℂ) : riemannLiouvilleSubstantialDeriv ν lam
      (fun s ↦ Complex.exp (-lam * (s : ℂ)) * c) t =
      (t ^ (-ν) / Real.Gamma (1 - ν)) • (Complex.exp (-lam * (t : ℂ)) * c) := by
  rw [riemannLiouvilleSubstantialDeriv_eq_conj (by
      rw [exp_mul_exp_neg_mul_fn lam (fun _ ↦ c)]
      exact (hasDerivAt_riemannLiouvilleIntegral_const hν ht c).differentiableAt),
    riemannLiouvilleSubstantialDerivConj_exp_neg_mul hν ht lam c]

/-- Singular kernel annihilation for `riemannLiouvilleSubstantialDeriv` ($0 < \alpha < 1$). -/
theorem riemannLiouvilleSubstantialDeriv_exp_neg_mul_rpow_sub_one {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (lam c : ℂ) : riemannLiouvilleSubstantialDeriv α lam
      (fun s ↦ Complex.exp (-lam * (s : ℂ)) * (((s ^ (α - 1) : ℝ) : ℂ) * c)) t = 0 := by
  have hev : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) *
      (Complex.exp (-lam * (s : ℂ)) * (((s ^ (α - 1) : ℝ) : ℂ) * c))) =ᶠ[𝓝 t]
      fun _ ↦ Real.Gamma α • c := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
      using rlIntegral_exp_mul_rpow_sub_one hα0 hα1 (mem_Ioi.mp hs) lam c
  rw [riemannLiouvilleSubstantialDeriv_eq_conj
      ((differentiableAt_const _).congr_of_eventuallyEq hev),
    riemannLiouvilleSubstantialDerivConj_def, riemannLiouvilleDeriv_def,
    hev.deriv_eq, deriv_const, mul_zero]

/-! ### Caputo Fractional Substantial Derivative and Fundamental Inversions -/

/-- Caputo fractional substantial derivative at anchor $0$. -/
noncomputable def caputoSubstantialDeriv (α : ℝ) (lam : ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-lam * (t : ℂ)) * caputoDeriv α 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s) t

/-- Definitional unfolding of `MeasureTheory.caputoSubstantialDeriv`. -/
lemma caputoSubstantialDeriv_def (α : ℝ) (lam : ℂ) (g : ℝ → ℂ) (t : ℝ) :
    caputoSubstantialDeriv α lam g t = Complex.exp (-lam * (t : ℂ)) *
      caputoDeriv α 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s) t := rfl

/-- Whenever $t \le 0$, `caputoSubstantialDeriv α lam g t = 0`. -/
@[grind =] theorem caputoSubstantialDeriv_of_le {α t : ℝ} (ht : t ≤ 0) (lam : ℂ) (g : ℝ → ℂ) :
    caputoSubstantialDeriv α lam g t = 0 := by
  rw [caputoSubstantialDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_of_le ht, mul_zero]

@[simp, grind =] theorem caputoSubstantialDeriv_at_zero (α : ℝ) (lam : ℂ) (g : ℝ → ℂ) :
    caputoSubstantialDeriv α lam g 0 = 0 := caputoSubstantialDeriv_of_le le_rfl lam g

@[simp, grind =] theorem caputoSubstantialDeriv_zero (α : ℝ) (lam : ℂ) (t : ℝ) :
    caputoSubstantialDeriv α lam 0 t = 0 := by
  rw [caputoSubstantialDeriv_def, exp_mul_zero_fn]
  exact mul_eq_zero_of_right _ (caputoDeriv_const α 0 0 t)

@[simp, grind =] theorem caputoSubstantialDeriv_smul (α : ℝ) (lam c : ℂ) (g : ℝ → ℂ) (t : ℝ) :
    caputoSubstantialDeriv α lam (c • g) t = c * caputoSubstantialDeriv α lam g t := by
  rw [caputoSubstantialDeriv_def, caputoSubstantialDeriv_def, caputoDeriv_def, caputoDeriv_def,
    show (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * (c • g) s) =
      fun s : ℝ ↦ c * (Complex.exp (lam * (s : ℂ)) * g s) from
        funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
    show deriv (fun s : ℝ ↦ c * (Complex.exp (lam * (s : ℂ)) * g s)) =
      c • deriv (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g s) from
        funext fun _ ↦ deriv_const_mul_field c,
    riemannLiouvilleIntegral_complex_smul]; ring

@[simp, grind =] theorem caputoSubstantialDeriv_neg (α : ℝ) (lam : ℂ) (g : ℝ → ℂ) (t : ℝ) :
    caputoSubstantialDeriv α lam (-g) t = -caputoSubstantialDeriv α lam g t := by
  simpa using caputoSubstantialDeriv_smul α lam (-1 : ℂ) g t

@[simp, grind =] theorem caputoSubstantialDeriv_lam_zero (α : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    caputoSubstantialDeriv α 0 g t = caputoDeriv α 0 g t := by simp [caputoSubstantialDeriv_def]

/-- Integral-differential representation on $(0, t)$ under pointwise differentiability of $g$:
${}_0^C D_t^{\alpha,\lambda} g(t) = {}_0 I_t^{1 - \alpha, \lambda}(g' + \lambda g)(t)$. -/
theorem caputoSubstantialDeriv_eq_riemannLiouvilleSubstantialIntegral {α t : ℝ} {lam : ℂ}
    {g : ℝ → ℂ} (hdiff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ g s) :
    caputoSubstantialDeriv α lam g t =
      riemannLiouvilleSubstantialIntegral (1 - α) lam (fun s ↦ deriv g s + lam * g s) t := by
  rw [caputoSubstantialDeriv_def, caputoDeriv_def, riemannLiouvilleSubstantialIntegral_def]
  congr 1; refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  change deriv ((fun u : ℝ ↦ Complex.exp (lam * (u : ℂ))) * g) s = _
  rw [((hasDerivAt_cexp_mul_ofReal lam s).mul (hdiff s hs).hasDerivAt).deriv]; ring

/-- Unconditional vanishing of `caputoSubstantialDeriv` on $s \mapsto \mathrm{e}^{-\lambda s} c$. -/
theorem caputoSubstantialDeriv_exp_neg_mul (α : ℝ) (lam c : ℂ) (t : ℝ) :
    caputoSubstantialDeriv α lam (fun s ↦ Complex.exp (-lam * (s : ℂ)) * c) t = 0 := by
  rw [caputoSubstantialDeriv_def, exp_mul_exp_neg_mul_fn lam (fun _ ↦ c),
    caputoDeriv_const, mul_zero]

/-- Caputo–Riemann–Liouville substantial relation (conjugated form) for $\alpha < 1$,
$g \in C^1([0, b]; \mathbb{C})$, and $t \in (0, b)$. -/
theorem caputoSubstantialDeriv_eq_conj_sub {α b t : ℝ} {lam : ℂ} {g : ℝ → ℂ}
    (hα : α < 1) (hg : ContDiffOn ℝ 1 g (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    caputoSubstantialDeriv α lam g t = riemannLiouvilleSubstantialDerivConj α lam
      (fun s ↦ g s - Complex.exp (-lam * (s : ℂ)) * g 0) t := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp (lam * (s : ℂ)) * g s - g 0
  have hf_eq : (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) *
      (g s - Complex.exp (-lam * (s : ℂ)) * g 0)) = f := by
    ext s; dsimp [f]; rw [mul_sub, ← mul_assoc, cexp_mul_cexp_neg, one_mul]
  have hf_c1 : ContDiffOn ℝ 1 f (Icc 0 b) :=
    ((contDiff_cexp_mul_ofReal lam).contDiffOn.mul hg).sub contDiffOn_const
  rw [riemannLiouvilleSubstantialDerivConj_def, hf_eq,
    riemannLiouvilleDeriv_eq_caputoDeriv_add hα hf_c1 ht, show f 0 = 0 by simp [f],
    smul_zero, add_zero, caputoSubstantialDeriv_def, caputoDeriv_def, caputoDeriv_def]
  congr 1; exact riemannLiouvilleIntegral_congr fun _ _ ↦ (deriv_sub_const (g 0)).symm

/-- **Caputo–Riemann–Liouville substantial relation** for $\alpha < 1$,
$g \in C^1([0, b]; \mathbb{C})$, and $t \in (0, b)$. -/
theorem caputoSubstantialDeriv_eq_riemannLiouvilleSubstantialDeriv_sub {α b t : ℝ} {lam : ℂ}
    {g : ℝ → ℂ} (hα : α < 1) (hg : ContDiffOn ℝ 1 g (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    caputoSubstantialDeriv α lam g t = riemannLiouvilleSubstantialDeriv α lam
      (fun s ↦ g s - Complex.exp (-lam * (s : ℂ)) * g 0) t := by
  have hf_c1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) *
      (g s - Complex.exp (-lam * (s : ℂ)) * g 0)) (Icc 0 b) :=
    (contDiff_cexp_mul_ofReal lam).contDiffOn.mul
      (hg.sub ((contDiff_cexp_mul_ofReal (-lam)).contDiffOn.mul contDiffOn_const))
  rw [riemannLiouvilleSubstantialDeriv_eq_conj
      (differentiableAt_riemannLiouvilleIntegral_of_contDiffOn (1 - α) (by linarith) hf_c1 ht),
    caputoSubstantialDeriv_eq_conj_sub hα hg ht]

/-- Expanded Caputo–Riemann–Liouville substantial boundary defect formula for $\alpha < 1$,
$g \in C^1([0, b]; \mathbb{C})$, and $t \in (0, b)$. -/
theorem caputoSubstantialDeriv_eq_riemannLiouvilleSubstantialDeriv_sub_const {α b t : ℝ}
    {lam : ℂ} {g : ℝ → ℂ} (hα : α < 1) (hg : ContDiffOn ℝ 1 g (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    caputoSubstantialDeriv α lam g t = riemannLiouvilleSubstantialDeriv α lam g t -
      (t ^ (-α) / Real.Gamma (1 - α)) • (Complex.exp (-lam * (t : ℂ)) * g 0) := by
  have hf_c1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g s) (Icc 0 b) :=
    (contDiff_cexp_mul_ofReal lam).contDiffOn.mul hg
  rw [riemannLiouvilleSubstantialDeriv_eq_conj
      (differentiableAt_riemannLiouvilleIntegral_of_contDiffOn (1 - α) (by linarith) hf_c1 ht),
    riemannLiouvilleSubstantialDerivConj_def,
    riemannLiouvilleDeriv_eq_caputoDeriv_add hα hf_c1 ht, caputoSubstantialDeriv_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, sub_zero, mul_add,
    Complex.real_smul]; ring

/-- **Sharpness counterexample**: continuity at $0$ cannot be omitted from
${}^C D_{0^+}^\alpha g(t) = D_{0^+}^\alpha(g - g(0))(t)$. -/
theorem exists_not_caputoDeriv_eq_riemannLiouvilleDeriv_sub :
    ∃ (α t : ℝ) (g : ℝ → ℂ), 0 < α ∧ α < 1 ∧ 0 < t ∧ (∀ s > 0, DifferentiableAt ℝ g s) ∧
      caputoDeriv α 0 g t ≠ riemannLiouvilleDeriv α 0 (fun s ↦ g s - g 0) t := by
  let g : ℝ → ℂ := fun s ↦ if s ≤ 0 then 0 else 1
  refine ⟨2⁻¹, 1, g, by norm_num, by norm_num, zero_lt_one, fun s hs ↦
    (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hs] with u hu; simp [g, not_le.mpr (mem_Ioi.mp hu)]), ?_⟩
  have hcap : caputoDeriv 2⁻¹ 0 g 1 = 0 := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_congr (g := (0 : ℝ → ℂ)) fun s hs ↦ by
      have hev : g =ᶠ[𝓝 s] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds hs.1] with u hu; simp [g, not_le.mpr (mem_Ioi.mp hu)]
      rw [hev.deriv_eq, deriv_const]; rfl, riemannLiouvilleIntegral_zero]
  have hrl : riemannLiouvilleDeriv 2⁻¹ 0 (fun s ↦ g s - g 0) 1 = ((Real.Gamma 2⁻¹)⁻¹ : ℂ) := by
    rw [riemannLiouvilleDeriv_def, (show riemannLiouvilleIntegral (1 - 2⁻¹) 0 (fun s ↦ g s - g 0)
        =ᶠ[𝓝 1] riemannLiouvilleIntegral (1 - 2⁻¹) 0 (fun _ ↦ (1 : ℂ)) by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with s _
      exact riemannLiouvilleIntegral_congr fun u hu ↦ by simp [g, not_le.mpr hu.1]).deriv_eq,
      (hasDerivAt_riemannLiouvilleIntegral_const (ν := 2⁻¹) (by norm_num) zero_lt_one 1).deriv]
    simp [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Complex.real_smul]
  rw [hcap, hrl]
  exact (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne')).symm

/-- **Left-inversion of the fractional substantial integral** ($0 < \mu < 1$). -/
theorem riemannLiouvilleSubstantialDeriv_riemannLiouvilleSubstantialIntegral
    {μ b t : ℝ} {lam : ℂ} {g : ℝ → ℂ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hg_int : IntervalIntegrable g volume 0 b) (hg_cont : ContinuousAt g t) (ht : t ∈ Ioo 0 b) :
    riemannLiouvilleSubstantialDeriv μ lam
      (riemannLiouvilleSubstantialIntegral μ lam g) t = g t := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp (lam * (s : ℂ)) * g s
  have hf_int : IntervalIntegrable f volume 0 b :=
    hg_int.continuousOn_mul (continuous_cexp_mul_ofReal lam).continuousOn
  have hcancel := exp_mul_substantialIntegral_fn μ lam g
  have hev : riemannLiouvilleIntegral (1 - μ) 0 (riemannLiouvilleIntegral μ 0 f) =ᶠ[𝓝 t]
      fun y ↦ ∫ s in (0 : ℝ)..y, f s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [riemannLiouvilleIntegral_comp_of_intervalIntegrable (by linarith) hμ0 (by linarith) hf_int
      (Ioo_subset_Icc_self hy), sub_add_cancel, riemannLiouvilleIntegral_one,
      intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
  have hderiv : HasDerivAt (riemannLiouvilleIntegral (1 - μ) 0 (riemannLiouvilleIntegral μ 0 f))
      (f t) t := (intervalIntegral.integral_hasDerivAt_right
      (hf_int.mono_set (uIcc_subset_uIcc_left (show t ∈ uIcc 0 b by
        rw [uIcc_of_le (ht.1.trans ht.2).le]; exact Ioo_subset_Icc_self ht)))
      ⟨Ioo 0 b, Ioo_mem_nhds ht.1 ht.2,
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (ht.1.trans ht.2).le).mp hf_int).1⟩
      ((continuous_cexp_mul_ofReal lam).continuousAt.mul hg_cont)).congr_of_eventuallyEq hev
  rw [riemannLiouvilleSubstantialDeriv_eq_conj (by rw [hcancel]; exact hderiv.differentiableAt),
    riemannLiouvilleSubstantialDerivConj_def, riemannLiouvilleDeriv_def, hcancel, hderiv.deriv]
  dsimp [f]; rw [← mul_assoc, cexp_neg_mul_cexp, one_mul]

/-- **Caputo–Volterra substantial right-inverse** ($0 < \alpha < 1$, $t \in [0, b]$). -/
theorem riemannLiouvilleSubstantialIntegral_caputoSubstantialDeriv
    {α b t : ℝ} {lam : ℂ} {g : ℝ → ℂ} (hα0 : 0 < α) (hα1 : α < 1)
    (hg : ContDiffOn ℝ 1 g (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    riemannLiouvilleSubstantialIntegral α lam (caputoSubstantialDeriv α lam g) t =
      g t - Complex.exp (-lam * (t : ℂ)) * g 0 := by
  rw [riemannLiouvilleSubstantialIntegral_def,
    show (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * caputoSubstantialDeriv α lam g s) =
      caputoDeriv α 0 (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g s) from funext fun s ↦ by
        rw [caputoSubstantialDeriv_def, ← mul_assoc, cexp_mul_cexp_neg, one_mul],
    riemannLiouvilleIntegral_caputoDeriv hα0 hα1
      ((contDiff_cexp_mul_ofReal lam).contDiffOn.mul hg) ht,
    mul_sub, ← mul_assoc, cexp_neg_mul_cexp, one_mul]; simp

/-- **Right-inversion of `riemannLiouvilleSubstantialDeriv`** ($0 < \mu < 1$, $t \in (0, b]$). -/
theorem riemannLiouvilleSubstantialIntegral_riemannLiouvilleSubstantialDeriv
    {μ b t : ℝ} {lam : ℂ} {g : ℝ → ℂ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hg : ContDiffOn ℝ 1 g (Icc 0 b)) (ht : t ∈ Ioc 0 b) :
    riemannLiouvilleSubstantialIntegral μ lam
      (riemannLiouvilleSubstantialDeriv μ lam g) t = g t := by
  have hf_c1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g s) (Icc 0 b) :=
    (contDiff_cexp_mul_ofReal lam).contDiffOn.mul hg
  have hb : 0 < b := ht.1.trans_le ht.2
  let c₀ : ℂ := (Real.Gamma (1 - μ) : ℂ)⁻¹ * g 0
  have hG1 : (Real.Gamma (1 - μ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcongr : riemannLiouvilleSubstantialIntegral μ lam
      (riemannLiouvilleSubstantialDeriv μ lam g) t =
      riemannLiouvilleSubstantialIntegral μ lam (caputoSubstantialDeriv μ lam g +
        fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ)) * (((s ^ (-μ) : ℝ) : ℂ) * c₀)) t :=
    riemannLiouvilleSubstantialIntegral_congr fun s hs ↦ by
      rw [Pi.add_apply, caputoSubstantialDeriv_eq_riemannLiouvilleSubstantialDeriv_sub_const
        hμ1 hg ⟨hs.1, hs.2.trans_le ht.2⟩]; simp only [c₀, Complex.real_smul, Complex.ofReal_div]
      ring
  have hcap_int : RiemannLiouvilleIntegrable μ 0
      (fun s ↦ Complex.exp (lam * (s : ℂ)) * caputoSubstantialDeriv μ lam g s) t :=
    IntegrableOn.congr_fun (ContinuousOn.riemannLiouvilleIntegrable hμ0
      ((continuousOn_riemannLiouvilleIntegral (α := 1 - μ) (by linarith) hb.le
        (hf_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl)).mono
          (Icc_subset_Icc_right ht.2))) (fun s hs ↦ by
        dsimp only; congr 1
        rw [caputoSubstantialDeriv_def, ← mul_assoc, cexp_mul_cexp_neg, one_mul, caputoDeriv_def]
        exact riemannLiouvilleIntegral_congr fun u hu ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans (hs.2.trans_le ht.2))))
      measurableSet_Ioo
  have hrpow1 : RiemannLiouvilleIntegrable μ 0 (fun s ↦ ((s ^ (-μ) : ℝ) : ℂ) * 1) t :=
    Integrable.of_integral_ne_zero (by
      rw [← riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_rpow_complex hμ0 (by linarith) ht.1 1,
        show -μ + 1 = 1 - μ by ring, show μ + -μ + 1 = 1 by ring, show μ + -μ = 0 by ring,
        Real.Gamma_one, div_one, Real.rpow_zero, mul_one, Complex.real_smul, mul_one]; exact hG1)
  have hrpow_int : RiemannLiouvilleIntegrable μ 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) *
      (Complex.exp (-lam * (s : ℂ)) * (((s ^ (-μ) : ℝ) : ℂ) * c₀))) t :=
    IntegrableOn.congr_fun (hrpow1.const_mul c₀) (fun s _ ↦ by
      dsimp only; rw [← mul_assoc, cexp_mul_cexp_neg, one_mul]
      simp only [Complex.real_smul, mul_one]; ring) measurableSet_Ioo
  rw [hcongr, riemannLiouvilleSubstantialIntegral_add hcap_int hrpow_int,
    riemannLiouvilleSubstantialIntegral_caputoSubstantialDeriv hμ0 hμ1 hg (Ioc_subset_Icc_self ht),
    riemannLiouvilleSubstantialIntegral_exp_neg_mul_rpow hμ0 (by linarith) ht.1 lam c₀,
    show -μ + 1 = 1 - μ by ring, show μ + -μ + 1 = 1 by ring, show μ + -μ = 0 by ring,
    Real.Gamma_one, div_one, Real.rpow_zero, mul_one, Complex.real_smul]
  dsimp [c₀]; rw [← mul_assoc, ← mul_assoc,
    show (Real.Gamma (1 - μ) : ℂ) * Complex.exp (-lam * (t : ℂ)) * (Real.Gamma (1 - μ) : ℂ)⁻¹ =
      Complex.exp (-lam * (t : ℂ)) by field_simp [hG1], sub_add_cancel]

/-- **Left-inversion of `caputoSubstantialDeriv` by ${}_0 D_t^{1-\alpha,\lambda}$**. -/
theorem riemannLiouvilleSubstantialDeriv_caputoSubstantialDeriv
    {α b t : ℝ} {lam : ℂ} {g : ℝ → ℂ} (hα0 : 0 < α) (hα1 : α < 1)
    (hg : ContDiffOn ℝ 1 g (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    riemannLiouvilleSubstantialDeriv (1 - α) lam (caputoSubstantialDeriv α lam g) t =
      deriv g t + lam * g t := by
  have hb : 0 < b := ht.1.trans ht.2
  let h : ℝ → ℂ := fun s ↦ derivWithin g (Icc 0 b) s + lam * g s
  have hh_cont : ContinuousOn h (Icc 0 b) :=
    (hg.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl).add
      (continuousOn_const.mul hg.continuousOn)
  have hcap_eq : EqOn (caputoSubstantialDeriv α lam g)
      (riemannLiouvilleSubstantialIntegral (1 - α) lam h) (Ioc 0 b) := fun s hs ↦ by
    rw [caputoSubstantialDeriv_eq_riemannLiouvilleSubstantialIntegral fun u hu ↦
        (hg.differentiableOn one_ne_zero u ⟨hu.1.le, hu.2.le.trans hs.2⟩).differentiableAt
          (Icc_mem_nhds hu.1 (hu.2.trans_le hs.2))]
    exact riemannLiouvilleSubstantialIntegral_congr fun u hu ↦ by
      dsimp [h]; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le hs.2))]
  have hev_I : riemannLiouvilleSubstantialIntegral (1 - (1 - α)) lam
      (caputoSubstantialDeriv α lam g) =ᶠ[𝓝 t] riemannLiouvilleSubstantialIntegral (1 - (1 - α)) lam
        (riemannLiouvilleSubstantialIntegral (1 - α) lam h) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact riemannLiouvilleSubstantialIntegral_congr fun u hu ↦ hcap_eq ⟨hu.1, hu.2.le.trans hs.2.le⟩
  rw [riemannLiouvilleSubstantialDeriv_def, hev_I.deriv_eq, hev_I.eq_of_nhds,
    ← riemannLiouvilleSubstantialDeriv_def,
    riemannLiouvilleSubstantialDeriv_riemannLiouvilleSubstantialIntegral (lam := lam)
      (by linarith) (by linarith) (hh_cont.intervalIntegrable_of_Icc hb.le)
      ((hh_cont t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)) ht]
  dsimp [h]; rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-! ### Unilateral Laplace Transform Formulas -/

/-- **Power formula for `PaleyWiener.oneSidedLaplace`**:
$\mathcal{L}[t \mapsto t^{\alpha - 1}](z) = \Gamma(\alpha) z^{-\alpha}$. -/
theorem oneSidedLaplace_rpow_sub_one {α : ℝ} {z : ℂ} (hα : 0 < α) (hz : 0 < z.re) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ((t ^ (α - 1) : ℝ) : ℂ)) z =
      (Real.Gamma α : ℂ) * z ^ (-(α : ℂ)) := by
  rw [PaleyWiener.oneSidedLaplace_def,
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [Complex.ofReal_cpow ht.le, Complex.ofReal_sub, Complex.ofReal_one],
    Complex.integral_cexp_neg_mul_cpow_Ioi (by simpa using hα) hz, Complex.Gamma_ofReal]

/-- Unilateral Laplace transform of $1$: $\mathcal{L}[1](z) = z^{-1}$ for $\mathrm{Re}(z) > 0$. -/
theorem oneSidedLaplace_const_one {z : ℂ} (hz : 0 < z.re) :
    PaleyWiener.oneSidedLaplace (fun _ : ℝ ↦ (1 : ℂ)) z = z⁻¹ := by
  simpa [Real.Gamma_one, Complex.cpow_neg_one] using oneSidedLaplace_rpow_sub_one one_pos hz

/-- Unilateral Laplace transform of $t \mapsto t$: $\mathcal{L}[t](z) = (z^2)^{-1}$. -/
theorem oneSidedLaplace_id {z : ℂ} (hz : 0 < z.re) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (t : ℂ)) z = (z ^ 2)⁻¹ := by
  have h := oneSidedLaplace_rpow_sub_one (α := 2) (by norm_num) hz
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hcpow : z ^ (-(2 : ℂ)) = (z ^ 2)⁻¹ := by
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  simpa [show (2 : ℝ) - 1 = 1 by ring, hG2, hcpow] using h

/-- **Frequency-shift identity** for `PaleyWiener.oneSidedLaplace`. -/
theorem oneSidedLaplace_exp_neg_mul (lam : ℂ) (g : ℝ → ℂ) (z : ℂ) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)) * g t) z =
      PaleyWiener.oneSidedLaplace g (z + lam) := by
  rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

private lemma oneSidedLaplace_exp_mul_shift (lam : ℂ) (g : ℝ → ℂ) (z : ℂ) :
    PaleyWiener.oneSidedLaplace (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * g s) (z + lam) =
      PaleyWiener.oneSidedLaplace g z := by
  simpa [neg_neg] using oneSidedLaplace_exp_neg_mul (-lam) g (z + lam)

private lemma integrableOn_exp_neg_mul_rpow_sub_one {α : ℝ} {w : ℂ} (hα : 0 < α) (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * ((t ^ (α - 1) : ℝ) : ℂ)) (Ioi 0) :=
  (Complex.integrableOn_cexp_neg_mul_cpow_Ioi (μ := (α : ℂ)) (by simpa using hα) hw).congr_fun
    (fun t (ht : 0 < t) ↦ by
      dsimp only; rw [Complex.ofReal_cpow ht.le, Complex.ofReal_sub, Complex.ofReal_one])
    measurableSet_Ioi

private lemma integrableOn_exp_shift {z lam : ℂ} {g : ℝ → ℂ}
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z + lam) * (t : ℂ)) *
      (Complex.exp (lam * (t : ℂ)) * g t)) (Ioi 0) :=
  hg.congr_fun (fun _ _ ↦ by dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring)
    measurableSet_Ioi

/-- **Unilateral Laplace convolution theorem** for `PaleyWiener.causalConv` on causal $g$. -/
theorem oneSidedLaplace_causalConv {f g : ℝ → ℂ} {z : ℂ} (hg_causal : ∀ u ≤ 0, g u = 0)
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (PaleyWiener.causalConv f g) z =
      PaleyWiener.oneSidedLaplace f z * PaleyWiener.oneSidedLaplace g z := by
  have hpos := integral_posConvolution hf hg (ContinuousLinearMap.mul ℝ ℂ)
  rw [ContinuousLinearMap.mul_apply'] at hpos
  rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
    PaleyWiener.oneSidedLaplace_def, ← hpos]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [PaleyWiener.causalConv_def, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
    ← inter_eq_right.mpr Ioo_subset_Ioi_self, ← setIntegral_indicator measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  by_cases hst : s < t
  · have hexp : Complex.exp (-z * (t : ℂ)) =
        Complex.exp (-z * (s : ℂ)) * Complex.exp (-z * ((t - s : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs, hst⟩),
      ContinuousLinearMap.mul_apply', hexp]; ring
  · simp only [indicator_of_notMem (fun h : s ∈ Ioo 0 t ↦ hst h.2),
      hg_causal (t - s) (by linarith), mul_zero]

/-- **Integration by parts for `PaleyWiener.oneSidedLaplace`**:
$\mathcal{L}[h'](z) = z \mathcal{L}[h](z) - h_0$. -/
theorem oneSidedLaplace_deriv_of_tendsto {h : ℝ → ℂ} {z h₀ : ℂ}
    (hdiff : ∀ t > 0, DifferentiableAt ℝ h t) (h0 : Tendsto h (𝓝[>] 0) (𝓝 h₀))
    (hh : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * h t) (Ioi 0))
    (hh' : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * deriv h t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (deriv h) z = z * PaleyWiener.oneSidedLaplace h z - h₀ := by
  rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)))
      (-z * Complex.exp (-z * (t : ℂ))) t := fun t _ ↦ hasDerivAt_cexp_mul_ofReal (-z) t
  have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (deriv h t) t := fun t ht ↦ (hdiff t ht).hasDerivAt
  have hu'v : IntegrableOn ((fun t : ℝ ↦ -z * Complex.exp (-z * (t : ℂ))) * h) (Ioi 0) :=
    IntegrableOn.congr_fun (hh.const_mul (-z)) (fun _ _ ↦ by simp [Pi.mul_apply, mul_assoc])
      measurableSet_Ioi
  have h_zero : Tendsto ((fun s : ℝ ↦ Complex.exp (-z * (s : ℂ))) * h) (𝓝[>] 0) (𝓝 h₀) := by
    simpa [Pi.mul_def] using (((continuous_cexp_mul_ofReal (-z)).continuousWithinAt
      (x := (0 : ℝ)) (s := Ioi 0)).tendsto.mul h0)
  rw [integral_Ioi_mul_deriv_eq_deriv_mul hu hv hh' hu'v h_zero
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t ht ↦ (hu t ht).mul (hv t ht))
      (hu'v.add hh') hh)]
  simp_rw [mul_assoc]; rw [integral_const_mul (-z)]; ring

private lemma complexPrabhakarIntegral_eq_rl (α : ℝ) (f : ℝ → ℂ) :
    complexPrabhakarIntegral 1 (α : ℂ) 0 0 0 f = riemannLiouvilleIntegral α 0 f := by
  ext x; rw [complexPrabhakarIntegral_zero_gamma, riemannLiouvilleIntegral_def,
    ← integral_const_mul, Complex.Gamma_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_cpow (sub_pos.mpr hu.2).le]
    push_cast; ring

private lemma integrableOn_exp_neg_mul_riemannLiouvilleIntegral {α : ℝ} {w : ℂ} {f : ℝ → ℂ}
    (hα : 0 < α) (hw : 0 < w.re)
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * f t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * riemannLiouvilleIntegral α 0 f t)
      (Ioi 0) := by
  simpa only [complexPrabhakarIntegral_eq_rl] using
    integrableOn_cexp_neg_mul_complexPrabhakarIntegral_zero (ρ := 1) (μ := (α : ℂ)) (ω := 0)
      (γ := 0) (by simp) (by simpa using hα) hw (by simpa using hw) hf

private lemma oneSidedLaplace_riemannLiouvilleIntegral {α : ℝ} {w : ℂ} {f : ℝ → ℂ}
    (hα : 0 < α) (hw : 0 < w.re)
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * f t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (riemannLiouvilleIntegral α 0 f) w =
      w ^ (-(α : ℂ)) * PaleyWiener.oneSidedLaplace f w := by
  simpa [complexPrabhakarIntegral_eq_rl] using PaleyWiener.oneSidedLaplace_complexPrabhakarIntegral
    (ρ := 1) (μ := (α : ℂ)) (ω := 0) (γ := 0) (by simp) (by simpa using hα) hw
    (by simpa using hw) hf

/-- **Laplace transform of `riemannLiouvilleSubstantialIntegral`** for $\alpha > 0$ and
$\mathrm{Re}(z + \lambda) > 0$:
$\mathcal{L}[{}_0 I_t^{\alpha,\lambda} g](z) = (z + \lambda)^{-\alpha} \mathcal{L}[g](z)$. -/
theorem oneSidedLaplace_riemannLiouvilleSubstantialIntegral {α : ℝ} {lam z : ℂ} {g : ℝ → ℂ}
    (hα : 0 < α) (hz : 0 < (z + lam).re)
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (riemannLiouvilleSubstantialIntegral α lam g) z =
      (z + lam) ^ (-(α : ℂ)) * PaleyWiener.oneSidedLaplace g z := by
  rw [show riemannLiouvilleSubstantialIntegral α lam g = fun t : ℝ ↦
      Complex.exp (-lam * (t : ℂ)) *
        riemannLiouvilleIntegral α 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s) t from
      funext (riemannLiouvilleSubstantialIntegral_def α lam g),
    oneSidedLaplace_exp_neg_mul,
    oneSidedLaplace_riemannLiouvilleIntegral hα hz (integrableOn_exp_shift hg),
    oneSidedLaplace_exp_mul_shift]

/-- **Laplace transform of `riemannLiouvilleSubstantialDerivConj`** for $\alpha < 1$ and
$\mathrm{Re}(z + \lambda) > 0$:
$\mathcal{L}[{}_0 D_t^{\alpha,\lambda} g](z) = (z + \lambda)^\alpha \mathcal{L}[g](z) - L_0$. -/
theorem oneSidedLaplace_riemannLiouvilleSubstantialDerivConj {α : ℝ} {lam z L₀ : ℂ} {g : ℝ → ℂ}
    (hα : α < 1) (hz : 0 < (z + lam).re)
    (hdiff : ∀ t > 0, DifferentiableAt ℝ
      (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s)) t)
    (h0 : Tendsto (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s))
      (𝓝[>] 0) (𝓝 L₀))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Ioi 0))
    (hgD : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      riemannLiouvilleSubstantialDerivConj α lam g t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (riemannLiouvilleSubstantialDerivConj α lam g) z =
      (z + lam) ^ (α : ℂ) * PaleyWiener.oneSidedLaplace g z - L₀ := by
  let h : ℝ → ℂ := riemannLiouvilleIntegral (1 - α) 0 fun s ↦ Complex.exp (lam * (s : ℂ)) * g s
  have hf_int := integrableOn_exp_shift (lam := lam) hg
  have hh'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z + lam) * (t : ℂ)) * deriv h t)
      (Ioi 0) := hgD.congr_fun (fun _ _ ↦ by
    dsimp only [h]; rw [riemannLiouvilleSubstantialDerivConj_def, riemannLiouvilleDeriv_def,
      ← mul_assoc, ← Complex.exp_add]; congr 2; ring) measurableSet_Ioi
  have hw_ne : z + lam ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  rw [show riemannLiouvilleSubstantialDerivConj α lam g =
      fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)) * deriv h t from funext fun _ ↦ by
        rw [riemannLiouvilleSubstantialDerivConj_def, riemannLiouvilleDeriv_def],
    oneSidedLaplace_exp_neg_mul,
    oneSidedLaplace_deriv_of_tendsto hdiff h0
      (integrableOn_exp_neg_mul_riemannLiouvilleIntegral (by linarith) hz hf_int) hh'_int,
    oneSidedLaplace_riemannLiouvilleIntegral (by linarith) hz hf_int,
    oneSidedLaplace_exp_mul_shift, ← mul_assoc]
  congr 2; nth_rewrite 1 [← Complex.cpow_one (z + lam)]
  rw [← Complex.cpow_add _ _ hw_ne]; congr 1; push_cast; ring

/-- **Laplace transform of `riemannLiouvilleSubstantialDeriv`** for $\alpha < 1$ and
$\mathrm{Re}(z + \lambda) > 0$:
$\mathcal{L}[{}_0 D_t^{\alpha,\lambda} g](z) = (z + \lambda)^\alpha \mathcal{L}[g](z) - L_0$. -/
theorem oneSidedLaplace_riemannLiouvilleSubstantialDeriv {α : ℝ} {lam z L₀ : ℂ} {g : ℝ → ℂ}
    (hα : α < 1) (hz : 0 < (z + lam).re)
    (hdiff : ∀ t > 0, DifferentiableAt ℝ
      (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s)) t)
    (h0 : Tendsto (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ Complex.exp (lam * (s : ℂ)) * g s))
      (𝓝[>] 0) (𝓝 L₀))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Ioi 0))
    (hgD : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      riemannLiouvilleSubstantialDeriv α lam g t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (riemannLiouvilleSubstantialDeriv α lam g) z =
      (z + lam) ^ (α : ℂ) * PaleyWiener.oneSidedLaplace g z - L₀ := by
  have heq : ∀ t ∈ Ioi (0 : ℝ), riemannLiouvilleSubstantialDeriv α lam g t =
      riemannLiouvilleSubstantialDerivConj α lam g t := fun t ht ↦
    riemannLiouvilleSubstantialDeriv_eq_conj (hdiff t ht)
  have hcongr : PaleyWiener.oneSidedLaplace (riemannLiouvilleSubstantialDeriv α lam g) z =
      PaleyWiener.oneSidedLaplace (riemannLiouvilleSubstantialDerivConj α lam g) z := by
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [heq t ht]
  rw [hcongr]
  exact oneSidedLaplace_riemannLiouvilleSubstantialDerivConj hα hz hdiff h0 hg
    (hgD.congr_fun (fun t ht ↦ by dsimp only; rw [heq t ht]) measurableSet_Ioi)

/-- **Laplace transform of `caputoSubstantialDeriv`** for $\alpha < 1$ and
$\mathrm{Re}(z + \lambda) > 0$: $\mathcal{L}[{}_0^C D_t^{\alpha,\lambda} g](z) =
(z + \lambda)^\alpha \mathcal{L}[g](z) - (z + \lambda)^{\alpha - 1} g(0)$. -/
theorem oneSidedLaplace_caputoSubstantialDeriv {α : ℝ} {lam z : ℂ} {g : ℝ → ℂ}
    (hα : α < 1) (hz : 0 < (z + lam).re)
    (hdiff : ∀ t > 0, DifferentiableAt ℝ g t) (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Ioi 0))
    (hg' : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * deriv g t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (caputoSubstantialDeriv α lam g) z =
      (z + lam) ^ (α : ℂ) * PaleyWiener.oneSidedLaplace g z -
        (z + lam) ^ (((α - 1 : ℝ) : ℂ)) * g 0 := by
  let F : ℝ → ℂ := fun s ↦ deriv g s + lam * g s
  have hcongr : PaleyWiener.oneSidedLaplace (caputoSubstantialDeriv α lam g) z =
      PaleyWiener.oneSidedLaplace (riemannLiouvilleSubstantialIntegral (1 - α) lam F) z :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [caputoSubstantialDeriv_eq_riemannLiouvilleSubstantialIntegral fun s hs ↦ hdiff s hs.1]
  have hF_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * F t) (Ioi 0) :=
    IntegrableOn.congr_fun (hg'.add (hg.const_mul lam)) (fun _ _ ↦ by dsimp [F]; ring)
      measurableSet_Ioi
  have hLF : PaleyWiener.oneSidedLaplace F z =
      (z + lam) * PaleyWiener.oneSidedLaplace g z - g 0 := by
    rw [show PaleyWiener.oneSidedLaplace F z =
        PaleyWiener.oneSidedLaplace (deriv g) z + lam * PaleyWiener.oneSidedLaplace g z by
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
        PaleyWiener.oneSidedLaplace_def, ← integral_const_mul,
        ← integral_add hg' (hg.const_mul lam)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp [F]; ring,
      oneSidedLaplace_deriv_of_tendsto hdiff h0 hg hg']; ring
  have hw_ne : z + lam ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  rw [hcongr, oneSidedLaplace_riemannLiouvilleSubstantialIntegral (by linarith) hz hF_int, hLF,
    show -((1 - α : ℝ) : ℂ) = ((α - 1 : ℝ) : ℂ) by push_cast; ring, mul_sub, ← mul_assoc]
  congr 2; nth_rewrite 2 [← Complex.cpow_one (z + lam)]
  rw [← Complex.cpow_add _ _ hw_ne]; congr 1; push_cast; ring

/-- Non-vacuity witness for `oneSidedLaplace_riemannLiouvilleSubstantialDeriv` with
nonzero boundary limit $L_0 = \Gamma(\alpha) c$. -/
theorem oneSidedLaplace_riemannLiouvilleSubstantialDeriv_exp_neg_mul_rpow_sub_one
    {α : ℝ} {lam z : ℂ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < (z + lam).re) (c : ℂ) :
    PaleyWiener.oneSidedLaplace (riemannLiouvilleSubstantialDeriv α lam
        (fun s ↦ Complex.exp (-lam * (s : ℂ)) * (((s ^ (α - 1) : ℝ) : ℂ) * c))) z =
      (z + lam) ^ (α : ℂ) * PaleyWiener.oneSidedLaplace
        (fun s ↦ Complex.exp (-lam * (s : ℂ)) * (((s ^ (α - 1) : ℝ) : ℂ) * c)) z -
        Real.Gamma α • c :=
  oneSidedLaplace_riemannLiouvilleSubstantialDeriv hα1 hz
    (fun t ht ↦ (differentiableAt_const _).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
        using rlIntegral_exp_mul_rpow_sub_one hα0 hα1 (mem_Ioi.mp hs) lam c))
    (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs
      using (rlIntegral_exp_mul_rpow_sub_one hα0 hα1 hs lam c).symm))
    (IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_rpow_sub_one hα0 hz).const_mul c)
      (fun t _ ↦ by
        rw [show Complex.exp (-(z + lam) * (t : ℂ)) =
            Complex.exp (-z * (t : ℂ)) * Complex.exp (-lam * (t : ℂ)) by
          rw [← Complex.exp_add]; congr 1; ring]; ring) measurableSet_Ioi)
    (IntegrableOn.congr_fun (integrableOn_zero (s := Ioi (0 : ℝ))) (fun t (ht : 0 < t) ↦ by
      rw [riemannLiouvilleSubstantialDeriv_exp_neg_mul_rpow_sub_one hα0 hα1 ht lam c, mul_zero])
      measurableSet_Ioi)

/-- Non-vacuity witness for `oneSidedLaplace_caputoSubstantialDeriv`. -/
theorem oneSidedLaplace_caputoSubstantialDeriv_exp_neg_mul {α : ℝ} {lam z : ℂ}
    (hα : α < 1) (hz : 0 < (z + lam).re) (c : ℂ) :
    PaleyWiener.oneSidedLaplace
        (caputoSubstantialDeriv α lam (fun s ↦ Complex.exp (-lam * (s : ℂ)) * c)) z =
      (z + lam) ^ (α : ℂ) *
        PaleyWiener.oneSidedLaplace (fun s ↦ Complex.exp (-lam * (s : ℂ)) * c) z -
        (z + lam) ^ (((α - 1 : ℝ) : ℂ)) * c := by
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      (Complex.exp (-lam * (t : ℂ)) * c)) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_rpow_sub_one one_pos hz).mul_const c)
      (fun _ _ ↦ by
        simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one]
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring) measurableSet_Ioi
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using
    oneSidedLaplace_caputoSubstantialDeriv hα hz (g := fun s ↦ Complex.exp (-lam * (s : ℂ)) * c)
      (fun t _ ↦ ((hasDerivAt_cexp_mul_ofReal (-lam) t).mul_const c).differentiableAt)
      (((continuous_cexp_mul_ofReal (-lam)).mul continuous_const).continuousWithinAt.tendsto) hint
      (IntegrableOn.congr_fun (hint.const_mul (-lam)) (fun t _ ↦ by
        rw [((hasDerivAt_cexp_mul_ofReal (-lam) t).mul_const c).deriv]; ring) measurableSet_Ioi)

/-- **Sharpness counterexample**: $\mathrm{Re}(z + \lambda) > 0$ cannot be omitted from
`oneSidedLaplace_riemannLiouvilleSubstantialIntegral`, even when $\mathcal{L}[g](z)$ converges. -/
theorem exists_not_oneSidedLaplace_riemannLiouvilleSubstantialIntegral_of_re_nonpos :
    ∃ (α : ℝ) (lam z : ℂ) (g : ℝ → ℂ), 0 < α ∧ α < 1 ∧ (z + lam).re < 0 ∧
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Ioi 0) ∧
      PaleyWiener.oneSidedLaplace (riemannLiouvilleSubstantialIntegral α lam g) z ≠
        (z + lam) ^ (-(α : ℂ)) * PaleyWiener.oneSidedLaplace g z := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-2 * (t : ℂ))
  refine ⟨2⁻¹, 0, -1, g, by norm_num, by norm_num, by simp,
    IntegrableOn.congr_fun (integrableOn_exp_neg_mul_rpow_sub_one one_pos (w := 1) (by norm_num))
      (fun _ _ ↦ by
        dsimp only [g]; simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one,
          ← Complex.exp_add]; congr 1; ring) measurableSet_Ioi, fun heq ↦ ?_⟩
  have hLg : PaleyWiener.oneSidedLaplace g (-1) = 1 := by
    have h := oneSidedLaplace_exp_neg_mul 2 (fun _ : ℝ ↦ (1 : ℂ)) (-1)
    simp only [mul_one] at h
    rw [show g = fun t : ℝ ↦ Complex.exp (-2 * (t : ℂ)) from rfl, h,
      show (-1 : ℂ) + 2 = 1 by norm_num, oneSidedLaplace_const_one (by norm_num), inv_one]
  have hlhs_im : (PaleyWiener.oneSidedLaplace
      (riemannLiouvilleSubstantialIntegral 2⁻¹ 0 g) (-1)).im = 0 := by
    rw [PaleyWiener.oneSidedLaplace_def, show (fun t : ℝ ↦ Complex.exp (-(-1 : ℂ) * (t : ℂ)) *
          riemannLiouvilleSubstantialIntegral 2⁻¹ 0 g t) =
        fun t : ℝ ↦ ((Real.exp t *
          riemannLiouvilleIntegral 2⁻¹ 0 (fun s : ℝ ↦ Real.exp (-2 * s)) t : ℝ) : ℂ) from
      funext fun t ↦ by
        rw [riemannLiouvilleSubstantialIntegral_lam_zero,
          show g = fun s : ℝ ↦ ((Real.exp (-2 * s) : ℝ) : ℂ) from
            funext fun s ↦ by rw [Complex.ofReal_exp]; push_cast; ring,
          riemannLiouvilleIntegral_ofReal, Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2; ring,
      integral_complex_ofReal, Complex.ofReal_im]
  have hrhs_im :
      (((-1 : ℂ) + 0) ^ (-(2⁻¹ : ℂ)) * PaleyWiener.oneSidedLaplace g (-1)).im = -1 := by
    rw [add_zero, hLg, mul_one, Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
      show (Real.pi : ℂ) * Complex.I * -(2⁻¹ : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.add_im, Complex.mul_I_im, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_im, Complex.ofReal_re, Real.sin_neg,
      Real.sin_pi_div_two, zero_add]
  rw [heq, Complex.ofReal_inv, Complex.ofReal_ofNat] at hlhs_im; linarith

end MeasureTheory
