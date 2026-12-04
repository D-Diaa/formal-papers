module

public import PaperLib.Analysis.Fourier.HolderApprox.Basic

/-!
# Bernstein's $\ell^1$ Theorem and Pointwise Fourier Inversion for Circle Hölder Functions

This module proves Bernstein's supercritical $\ell^1$ summability theorem (`1 / 2 < α`) for unit
circle Hölder spaces $C^{0,\alpha}(\mathbb{T})$, derives weighted $|k|^\kappa$-summability bounds
for higher-order spaces $C^{\kappa,\alpha}(\mathbb{T})$, establishes unconditional pointwise
Laurent and exponential Fourier inversion on $\mathbb{T}$, and provides non-polynomial Lipschitz
and continuity-necessity witnesses.

## Main declarations

* `Fourier.exists_tsum_norm_circleFourierCoeff_le`,
  `Fourier.summable_norm_circleFourierCoeff`,
  `Fourier.exists_tsum_norm_circleFourierCoeff_le_ckHolderNorm`: quantitative Bernstein $\ell^1$
  theorem on $C^{0,\alpha}(\mathbb{T})$ for $\alpha > 1 / 2$.
* `Fourier.circleFourierCoeff_iterate_angularDeriv`,
  `Fourier.summable_pow_mul_norm_circleFourierCoeff`,
  `Fourier.exists_tsum_pow_mul_norm_circleFourierCoeff_le_holderSeminorm`,
  `Fourier.exists_tsum_pow_mul_norm_circleFourierCoeff_le`: iterated integration-by-parts formula
  and weighted $|k|^\kappa$-summability bounds on $C^{\kappa,\alpha}(\mathbb{T})$.
* `Fourier.hasSum_circleFourierCoeff_mul_zpow`,
  `Fourier.hasSum_circleFourierCoeff_mul_exp`,
  `Fourier.tsum_circleFourierCoeff_mul_exp`: unconditional pointwise Fourier inversion on
  `Metric.sphere (0 : ℂ) 1`.
* `Fourier.isCircleCkHolder_inv_two_sub`, `Fourier.circleFourierCoeff_inv_two_sub_nat`,
  `Fourier.not_isLaurentPolyOfDegLe_inv_two_sub`,
  `Fourier.summable_norm_circleFourierCoeff_inv_two_sub`,
  `Fourier.continuousOn_sphere_of_summable_norm_circleFourierCoeff`,
  `Fourier.circleFourierCoeff_indicator_singleton_one`,
  `Fourier.not_forall_hasSum_circleFourierCoeff_indicator_one`: non-polynomial Lipschitz witness
  `z ↦ (2 - z)⁻¹` and continuity necessity / point-indicator non-inversion witness.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Finset Pointwise Real

namespace Fourier

local instance factTwoPiPosBern : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma exp_I_mem_sphere (θ : ℝ) : Complex.exp (Complex.I * θ) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exists_exp_I_eq_of_mem_sphere {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ θ : ℝ, Complex.exp (Complex.I * θ) = ζ := by
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  refine ⟨Complex.arg ζ, ?_⟩
  rw [mul_comm]
  have h := Complex.norm_mul_exp_arg_mul_I ζ
  rwa [hζ, Complex.ofReal_one, one_mul] at h

private lemma norm_exp_I_sub_le (θ φ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ≤ |θ - φ| := by
  have hdiff (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s))
      (Complex.I * Complex.exp (Complex.I * t)) t := by
    simpa [mul_comm] using (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).cexp
  have hlip : LipschitzWith 1 (fun s : ℝ ↦ Complex.exp (Complex.I * s)) :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hdiff t).differentiableAt) fun t ↦ by
      rw [(hdiff t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_mul,
        Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa [dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul θ φ

private lemma fourier_two_pi_coe_eq_exp_I (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * θ) := by
  rw [fourier_coe_apply]; congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast; field_simp [hpi]

/-! ### 1. Quantitative Bernstein $\ell^1$ Theorem on $C^{0,\alpha}(\mathbb{T})$ -/

private def dyadicShell (r : ℕ) : Finset ℤ :=
  Finset.Ico (2 ^ r : ℤ) (2 ^ (r + 1) : ℤ) ∪ Finset.Ioc (-(2 ^ (r + 1) : ℤ)) (-(2 ^ r : ℤ))

private lemma card_dyadicShell (r : ℕ) : (dyadicShell r).card = 2 ^ (r + 1) := by
  have hdisj : Disjoint (Finset.Ico (2 ^ r : ℤ) (2 ^ (r + 1) : ℤ))
      (Finset.Ioc (-(2 ^ (r + 1) : ℤ)) (-(2 ^ r : ℤ))) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Ico] at hk1
    rw [Finset.mem_Ioc] at hk2
    have hpos : (0 : ℤ) < 2 ^ r := by positivity
    omega
  rw [dyadicShell, Finset.card_union_of_disjoint hdisj, Int.card_Ico, Int.card_Ioc]
  have hpow : (2 ^ (r + 1) : ℤ) - 2 ^ r = 2 ^ r := by rw [pow_succ]; ring
  have hpow' : -(2 ^ r : ℤ) - -(2 ^ (r + 1) : ℤ) = 2 ^ r := by rw [pow_succ]; ring
  rw [hpow, hpow', Int.toNat_pow_of_nonneg zero_le_two, show (2 : ℤ).toNat = 2 from rfl,
    pow_succ]
  omega

private lemma abs_bounds_of_mem_dyadicShell {r : ℕ} {k : ℤ} (hk : k ∈ dyadicShell r) :
    (2 : ℝ) ^ r ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (2 : ℝ) ^ (r + 1) := by
  rw [dyadicShell, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc] at hk
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hk0 : (0 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (le_trans (by positivity : (0 : ℤ) ≤ 2 ^ r) h1)
    rw [abs_of_nonneg hk0]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2.le⟩
  · have hk0 : (k : ℝ) ≤ 0 := by
      exact_mod_cast (h2.trans (neg_nonpos.mpr (by positivity : (0 : ℤ) ≤ 2 ^ r)))
    rw [abs_of_nonpos hk0]
    have h1' : (k : ℝ) ≥ -((2 : ℝ) ^ (r + 1)) := by exact_mod_cast h1.le
    have h2' : (k : ℝ) ≤ -((2 : ℝ) ^ r) := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩

private lemma mem_dyadicShell_log_natAbs {k : ℤ} (hk : k ≠ 0) :
    k ∈ dyadicShell (Nat.log 2 k.natAbs) := by
  set r := Nat.log 2 k.natAbs
  have hna_ne : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
  have hlo : (2 ^ r : ℤ) ≤ (k.natAbs : ℤ) := by exact_mod_cast Nat.pow_log_le_self 2 hna_ne
  have hhi : (k.natAbs : ℤ) < (2 ^ (r + 1) : ℤ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two k.natAbs
  rw [dyadicShell, Finset.mem_union]
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · right
    rw [Finset.mem_Ioc]
    have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hneg.le
    omega
  · left
    rw [Finset.mem_Ico]
    have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hpos.le
    omega

private lemma fourierCoeff_translate_right (F : C(AddCircle (2 * Real.pi), ℂ))
    (a : AddCircle (2 * Real.pi)) (k : ℤ) :
    fourierCoeff (fun x ↦ F (x + a)) k =
      fourier (T := 2 * Real.pi) k a * fourierCoeff (⇑F) k := by
  simp only [fourierCoeff]
  have hmul (x : AddCircle (2 * Real.pi)) :
      fourier (T := 2 * Real.pi) k a * fourier (T := 2 * Real.pi) (-k) (x + a) =
        fourier (T := 2 * Real.pi) (-k) x := by
    have hadd : k • a + (-k) • (x + a) = (-k) • x := by
      rw [zsmul_add, neg_zsmul, neg_zsmul]; abel
    rw [fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul, ← AddCircle.toCircle_add,
      hadd]
  have hchar (x : AddCircle (2 * Real.pi)) :
      fourier (T := 2 * Real.pi) (-k) x • F (x + a) =
        fourier (T := 2 * Real.pi) k a •
          (fourier (T := 2 * Real.pi) (-k) (x + a) • F (x + a)) := by
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hmul]
  simp_rw [hchar]
  rw [integral_smul, integral_add_right_eq_self
    (fun y : AddCircle (2 * Real.pi) ↦ fourier (T := 2 * Real.pi) (-k) y • F y) a, smul_eq_mul]

private lemma fourierCoeff_sub_continuous (F G : C(AddCircle (2 * Real.pi), ℂ)) (k : ℤ) :
    fourierCoeff (fun x ↦ F x - G x) k = fourierCoeff (⇑F) k - fourierCoeff (⇑G) k := by
  have hF : Integrable (⇑F) AddCircle.haarAddCircle :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hG : Integrable (⇑G) AddCircle.haarAddCircle :=
    G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsub : (fun x : AddCircle (2 * Real.pi) ↦ F x - G x) =
      (⇑F) + (-1 : ℂ) • (⇑G) := by
    ext x; simp [sub_eq_add_neg]
  rw [hsub, congr_fun (fourierCoeff.add hF (hG.smul (-1 : ℂ))) k, Pi.add_apply,
    fourierCoeff.const_smul, neg_one_smul, sub_eq_add_neg]

private lemma one_le_two_mul_abs_sin_of_mem_dyadicShell {r : ℕ} {k : ℤ}
    (hk : k ∈ dyadicShell r) :
    1 ≤ 2 * |Real.sin ((k : ℝ) * (Real.pi / (2 : ℝ) ^ (r + 2)))| := by
  set h : ℝ := Real.pi / (2 : ℝ) ^ (r + 2)
  have hh_pos : 0 < h := by positivity
  obtain ⟨hlo, hhi⟩ := abs_bounds_of_mem_dyadicShell hk
  have habs_mul : |(k : ℝ) * h| = |(k : ℝ)| * h := by rw [abs_mul, abs_of_pos hh_pos]
  have hpi4 : Real.pi / 4 ≤ |(k : ℝ)| * h := by
    calc Real.pi / 4 = (2 : ℝ) ^ r * (Real.pi / (2 : ℝ) ^ (r + 2)) := by
          rw [pow_add]; field_simp; norm_num
      _ ≤ |(k : ℝ)| * h := mul_le_mul_of_nonneg_right hlo hh_pos.le
  have hpi2 : |(k : ℝ)| * h ≤ Real.pi / 2 := by
    calc |(k : ℝ)| * h ≤ (2 : ℝ) ^ (r + 1) * (Real.pi / (2 : ℝ) ^ (r + 2)) :=
          mul_le_mul_of_nonneg_right hhi hh_pos.le
      _ = Real.pi / 2 := by rw [pow_succ _ (r + 1)]; field_simp
  have hsin_abs : |Real.sin ((k : ℝ) * h)| = Real.sin (|(k : ℝ)| * h) := by
    have h1 : |Real.sin ((k : ℝ) * h)| = |Real.sin (|(k : ℝ) * h|)| := by
      rcases le_total 0 ((k : ℝ) * h) with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, Real.sin_neg, abs_neg]
    rw [h1, habs_mul]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (hpi2.trans (by linarith [Real.pi_pos])))
  have hsin_mono : Real.sin (Real.pi / 4) ≤ Real.sin (|(k : ℝ)| * h) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi2 hpi4
  have hsqrt : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  rw [hsin_abs]
  linarith [Real.sin_pi_div_four]

private lemma sum_norm_circleFourierCoeff_dyadicShell_le {α : ℝ} (hα0 : 0 < α) {f : ℂ → ℂ}
    (hf : IsCircleCkHolder 0 α f) (r : ℕ) :
    ∑ k ∈ dyadicShell r, ‖circleFourierCoeff f k‖ ≤
      Real.pi ^ α * circleHolderSeminorm α f * ((2 : ℝ) ^ (1 / 2 - α)) ^ (r + 1) := by
  have hcont : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) := hf.1.continuous
  set fc : C(AddCircle (2 * Real.pi), ℂ) := circleToAddCircle f hcont
  set h : ℝ := Real.pi / (2 : ℝ) ^ (r + 2)
  have hh_pos : 0 < h := by positivity
  set ah : AddCircle (2 * Real.pi) := (h : AddCircle (2 * Real.pi))
  set gPlus : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x ↦ fc (x + ah), fc.continuous.comp (continuous_id.add continuous_const)⟩
  set gMinus : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x ↦ fc (x + (-ah)), fc.continuous.comp (continuous_id.add continuous_const)⟩
  set g : C(AddCircle (2 * Real.pi), ℂ) := gPlus - gMinus
  have hg_fc (k : ℤ) : ‖fourierCoeff (⇑g) k‖ =
      2 * |Real.sin ((k : ℝ) * h)| * ‖circleFourierCoeff f k‖ := by
    have h1 : fourierCoeff (⇑g) k =
        fourierCoeff (fun x ↦ fc (x + ah)) k - fourierCoeff (fun x ↦ fc (x + (-ah))) k :=
      fourierCoeff_sub_continuous gPlus gMinus k
    rw [h1, fourierCoeff_translate_right fc ah k, fourierCoeff_translate_right fc (-ah) k,
      ← sub_mul, norm_mul, ← circleFourierCoeff_eq_fourierCoeff f hcont k]
    congr 1
    have hneg_ah : -ah = ((-h : ℝ) : AddCircle (2 * Real.pi)) := by
      dsimp only [ah]; rw [AddCircle.coe_neg]
    rw [hneg_ah, fourier_two_pi_coe_eq_exp_I, fourier_two_pi_coe_eq_exp_I]
    set ψ : ℝ := (k : ℝ) * h
    have hexp1 : Complex.I * (k : ℂ) * (h : ℂ) = (ψ : ℂ) * Complex.I := by
      dsimp only [ψ]; push_cast; ring
    have hexp2 : Complex.I * (k : ℂ) * ((-h : ℝ) : ℂ) = (-(ψ : ℂ)) * Complex.I := by
      dsimp only [ψ]; push_cast; ring
    rw [hexp1, hexp2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hdiff : ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * Complex.I) -
        ((Real.cos ψ : ℂ) + -((Real.sin ψ : ℂ)) * Complex.I) =
        ((2 * Real.sin ψ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos two_pos]
  set B : ℝ := Real.pi ^ α * circleHolderSeminorm α f * ((2 : ℝ) ^ (-α)) ^ (r + 1)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le α) (circleHolderSeminorm_nonneg α f))
      (pow_nonneg (Real.rpow_nonneg zero_le_two _) _)
  have hg_pt (x : AddCircle (2 * Real.pi)) : ‖g x‖ ≤ B := by
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change ‖fc ((θ : AddCircle (2 * Real.pi)) + ah) -
        fc ((θ : AddCircle (2 * Real.pi)) + (-ah))‖ ≤ B
    dsimp only [ah]
    rw [← AddCircle.coe_neg, ← AddCircle.coe_add, ← AddCircle.coe_add,
      show θ + -h = θ - h by ring, circleToAddCircle_coe, circleToAddCircle_coe]
    have hhol : ‖f (Complex.exp (Complex.I * ((θ + h : ℝ) : ℂ))) -
        f (Complex.exp (Complex.I * ((θ - h : ℝ) : ℂ)))‖ ≤
        circleHolderSeminorm α f *
          ‖Complex.exp (Complex.I * ((θ + h : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((θ - h : ℝ) : ℂ))‖ ^ α :=
      norm_sub_le_circleHolderSeminorm hf.2
        (exp_I_mem_sphere (θ + h)) (exp_I_mem_sphere (θ - h))
    have hch : ‖Complex.exp (Complex.I * ((θ + h : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((θ - h : ℝ) : ℂ))‖ ≤ Real.pi / (2 : ℝ) ^ (r + 1) := by
      refine (norm_exp_I_sub_le (θ + h) (θ - h)).trans_eq ?_
      rw [show (θ + h) - (θ - h) = 2 * h by ring, abs_of_pos (by positivity)]
      dsimp only [h]; rw [pow_succ' _ (r + 1)]; field_simp
    refine (hhol.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hch hα0.le)
      (circleHolderSeminorm_nonneg α f))).trans_eq ?_
    dsimp only [B]
    rw [Real.div_rpow Real.pi_pos.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_natCast (2 : ℝ) (r + 1), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) (r + 1),
      ← Real.rpow_mul zero_le_two,
      show -(((r + 1 : ℕ) : ℝ) * α) = -α * ((r + 1 : ℕ) : ℝ) by ring]
    ring
  have hparseval : ∑ k ∈ dyadicShell r, ‖fourierCoeff (⇑g) k‖ ^ 2 ≤ B ^ 2 := by
    have hps := hasSum_sq_fourierCoeff
      (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ g)
    simp_rw [fourierCoeff_toLp] at hps
    have hsum_le : ∑ k ∈ dyadicShell r, ‖fourierCoeff (⇑g) k‖ ^ 2 ≤
        ∫ t : AddCircle (2 * Real.pi),
          ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ g) t‖ ^ 2
            ∂AddCircle.haarAddCircle :=
      hps.tsum_eq ▸ hps.summable.sum_le_tsum (dyadicShell r) (fun _ _ ↦ sq_nonneg _)
    have hint_eq : (∫ t : AddCircle (2 * Real.pi),
          ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ g) t‖ ^ 2
            ∂AddCircle.haarAddCircle) =
        ∫ t : AddCircle (2 * Real.pi), ‖g t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle g] with t ht
      exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht
    have hint_le : ∫ t : AddCircle (2 * Real.pi), ‖g t‖ ^ 2 ∂AddCircle.haarAddCircle ≤ B ^ 2 := by
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_const (B ^ 2)) (Eventually.of_forall fun t ↦ ?_)).trans_eq ?_
      · exact pow_le_pow_left₀ (norm_nonneg _) (hg_pt t) 2
      · simp
    exact hsum_le.trans (hint_eq.trans_le hint_le)
  have hshell_sq : ∑ k ∈ dyadicShell r, ‖circleFourierCoeff f k‖ ^ 2 ≤ B ^ 2 := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans hparseval
    rw [hg_fc k]
    have h1 := one_le_two_mul_abs_sin_of_mem_dyadicShell hk
    have hle : ‖circleFourierCoeff f k‖ ≤
        2 * |Real.sin ((k : ℝ) * h)| * ‖circleFourierCoeff f k‖ :=
      le_mul_of_one_le_left (norm_nonneg _) h1
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hcs : (∑ k ∈ dyadicShell r, ‖circleFourierCoeff f k‖) ^ 2 ≤
      ((2 : ℝ) ^ (r + 1)) * B ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (dyadicShell r) (fun _ ↦ (1 : ℝ))
      (fun k ↦ ‖circleFourierCoeff f k‖)
    simp only [one_mul, one_pow, Finset.sum_const, card_dyadicShell, nsmul_eq_mul, mul_one] at h1
    rw [Nat.cast_pow, Nat.cast_ofNat] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hshell_sq (pow_nonneg zero_le_two (r + 1)))
  have hrhs_sq : ((2 : ℝ) ^ (r + 1)) * B ^ 2 =
      (Real.pi ^ α * circleHolderSeminorm α f * ((2 : ℝ) ^ (1 / 2 - α)) ^ (r + 1)) ^ 2 := by
    have h2half : (((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (r + 1)) ^ 2 = (2 : ℝ) ^ (r + 1) := by
      rw [← pow_mul, mul_comm (r + 1) 2, pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul zero_le_two, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hq_prod : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (1 / 2 - α) := by
      rw [← Real.rpow_add two_pos, sub_eq_add_neg]
    dsimp only [B]
    rw [← h2half, mul_pow, mul_pow, ← mul_pow, ← hq_prod, mul_pow]
    ring
  rw [hrhs_sq] at hcs
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le α) (circleHolderSeminorm_nonneg α f))
      (pow_nonneg (Real.rpow_nonneg zero_le_two _) _))).mp hcs

private lemma sum_union_le_of_nonneg {s t : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∑ k ∈ s ∪ t, w k ≤ ∑ k ∈ s, w k + ∑ k ∈ t, w k := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w)
  have hnn : 0 ≤ ∑ k ∈ s ∩ t, w k := Finset.sum_nonneg fun k _ ↦ hw k
  linarith

private lemma sum_biUnion_range_le {S : ℕ → Finset ℤ} {w : ℤ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∀ R : ℕ, ∑ k ∈ (Finset.range R).biUnion S, w k ≤ ∑ r ∈ Finset.range R, ∑ k ∈ S r, w k
  | 0 => by simp
  | R + 1 => by
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
    exact (sum_union_le_of_nonneg hw).trans
      (add_le_add le_rfl (sum_biUnion_range_le hw R))

/-- **Bernstein's $\ell^1$ theorem** on $C^{0,\alpha}(\mathbb{T})$ (`1 / 2 < α`): there exists a
constant `C > 0`, depending only on `α`, such that every `f` satisfying `IsCircleCkHolder 0 α f`
has absolutely summable unit-circle Fourier coefficients with
`∑' k : ℤ, ‖circleFourierCoeff f k‖ ≤ ‖circleFourierCoeff f 0‖ + C * circleHolderSeminorm α f`. -/
theorem exists_tsum_norm_circleFourierCoeff_le {α : ℝ} (hα : 1 / 2 < α) :
    ∃ C > (0 : ℝ), ∀ f : ℂ → ℂ, IsCircleCkHolder 0 α f →
      Summable (fun k : ℤ ↦ ‖circleFourierCoeff f k‖) ∧
        (∑' k : ℤ, ‖circleFourierCoeff f k‖) ≤
          ‖circleFourierCoeff f 0‖ + C * circleHolderSeminorm α f := by
  have hα0 : 0 < α := by linarith
  set q : ℝ := (2 : ℝ) ^ (1 / 2 - α)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  set C : ℝ := Real.pi ^ α * (q / (1 - q))
  refine ⟨C, by positivity, fun f hf ↦ ?_⟩
  have hfin (F : Finset ℤ) : ∑ k ∈ F, ‖circleFourierCoeff f k‖ ≤
      ‖circleFourierCoeff f 0‖ + C * circleHolderSeminorm α f := by
    set R : ℕ := F.sup (fun k : ℤ ↦ Nat.log 2 k.natAbs) + 1
    have hsub : F ⊆ ({0} : Finset ℤ) ∪ (Finset.range R).biUnion dyadicShell := by
      intro k hk
      rw [Finset.mem_union, Finset.mem_singleton]
      rcases eq_or_ne k 0 with rfl | hkne
      · left; rfl
      · right
        rw [Finset.mem_biUnion]
        refine ⟨Nat.log 2 k.natAbs, Finset.mem_range.mpr ?_, mem_dyadicShell_log_natAbs hkne⟩
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j : ℤ ↦ Nat.log 2 j.natAbs) hk)
    have hstep1 : ∑ k ∈ F, ‖circleFourierCoeff f k‖ ≤
        ‖circleFourierCoeff f 0‖ +
          ∑ r ∈ Finset.range R, ∑ k ∈ dyadicShell r, ‖circleFourierCoeff f k‖ := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans ?_
      refine (sum_union_le_of_nonneg (fun _ ↦ norm_nonneg _)).trans ?_
      rw [Finset.sum_singleton]
      exact add_le_add le_rfl (sum_biUnion_range_le (fun _ ↦ norm_nonneg _) R)
    have hgeom : ∑ r ∈ Finset.range R, q ^ (r + 1) ≤ q / (1 - q) := by
      have hs : Summable (fun r : ℕ ↦ q ^ (r + 1)) := by
        simpa only [pow_succ'] using
          (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left q
      refine (hs.sum_le_tsum (Finset.range R) fun _ _ ↦ by positivity).trans_eq ?_
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt, ← div_eq_mul_inv]
    have hstep2 : ∑ r ∈ Finset.range R, ∑ k ∈ dyadicShell r, ‖circleFourierCoeff f k‖ ≤
        C * circleHolderSeminorm α f := by
      refine (Finset.sum_le_sum fun r _ ↦ sum_norm_circleFourierCoeff_dyadicShell_le hα0 hf r).trans
        ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hgeom
        (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le α)
          (circleHolderSeminorm_nonneg α f))).trans_eq (by dsimp only [C]; ring)
    exact hstep1.trans (add_le_add le_rfl hstep2)
  exact ⟨summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfin⟩

/-- Every `f ∈ C^{0,α}(𝕋)` with `1 / 2 < α` has absolutely summable unit-circle Fourier
coefficients. -/
theorem summable_norm_circleFourierCoeff {α : ℝ} (hα : 1 / 2 < α) {f : ℂ → ℂ}
    (hf : IsCircleCkHolder 0 α f) : Summable (fun k : ℤ ↦ ‖circleFourierCoeff f k‖) := by
  obtain ⟨_, _, h⟩ := exists_tsum_norm_circleFourierCoeff_le hα
  exact (h f hf).1

private lemma norm_circleFourierCoeff_le_circleSupNorm {f : ℂ → ℂ}
    (hf : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) (k : ℤ) :
    ‖circleFourierCoeff f k‖ ≤ circleSupNorm f := by
  rw [circleFourierCoeff_eq_fourierCoeff f hf k, fourierCoeff]
  refine (norm_integral_le_of_norm_le (integrable_const (circleSupNorm f))
    (Eventually.of_forall fun x ↦ ?_)).trans_eq (by simp)
  rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, ← norm_circleToAddCircle f hf]
  exact (circleToAddCircle f hf).norm_coe_le_norm x

/-- Total-norm form of Bernstein's $\ell^1$ theorem on $C^{0,\alpha}(\mathbb{T})$ (`1 / 2 < α`):
there exists `C > 0` such that `∑' k : ℤ, ‖circleFourierCoeff f k‖ ≤ C * circleCkHolderNorm 0 α f`
for every `f` satisfying `IsCircleCkHolder 0 α f`. -/
theorem exists_tsum_norm_circleFourierCoeff_le_ckHolderNorm {α : ℝ} (hα : 1 / 2 < α) :
    ∃ C > (0 : ℝ), ∀ f : ℂ → ℂ, IsCircleCkHolder 0 α f →
      (∑' k : ℤ, ‖circleFourierCoeff f k‖) ≤ C * circleCkHolderNorm 0 α f := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_tsum_norm_circleFourierCoeff_le hα
  refine ⟨1 + C₀, by positivity, fun f hf ↦ ?_⟩
  have h0 : ‖circleFourierCoeff f 0‖ ≤ circleCkHolderNorm 0 α f :=
    (norm_circleFourierCoeff_le_circleSupNorm hf.1.continuous 0).trans
      (circleSupNorm_iterate_le_circleCkHolderNorm (s := 0) (κ := 0) le_rfl α f)
  have hsemi : circleHolderSeminorm α f ≤ circleCkHolderNorm 0 α f :=
    circleHolderSeminorm_iterate_le_circleCkHolderNorm 0 α f
  exact ((hC₀ f hf).2.trans (add_le_add h0 (mul_le_mul_of_nonneg_left hsemi hC₀_pos.le))).trans_eq
    (by ring)

/-! ### 2. Weighted $\ell^1$ Summability for $C^{\kappa,\alpha}(\mathbb{T})$ -/

/-- Iterated angular differentiation multiplies the `k`-th unit-circle Fourier coefficient of a
`C^κ` angular profile by `(I * k) ^ κ`. -/
theorem circleFourierCoeff_iterate_angularDeriv (κ : ℕ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) (k : ℤ) :
    circleFourierCoeff (circleAngularDeriv^[κ] f) k =
      (Complex.I * (k : ℂ)) ^ κ * circleFourierCoeff f k := by
  induction κ with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      circleFourierCoeff_angularDeriv
        (contDiff_one_circleAngularDeriv_iterate hf (Nat.lt_succ_self m)) k,
      ih (hf.of_le (by exact_mod_cast Nat.le_succ m)), pow_succ']
    ring

private lemma norm_circleFourierCoeff_iterate_angularDeriv (κ : ℕ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) (k : ℤ) :
    ‖circleFourierCoeff (circleAngularDeriv^[κ] f) k‖ =
      |(k : ℝ)| ^ κ * ‖circleFourierCoeff f k‖ := by
  rw [circleFourierCoeff_iterate_angularDeriv κ hf k, norm_mul, norm_pow, norm_mul,
    Complex.norm_I, one_mul, show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs]

private lemma isCircleCkHolder_zero_iterate_angularDeriv :
    ∀ {κ : ℕ} {α : ℝ} {f : ℂ → ℂ},
      IsCircleCkHolder κ α f → IsCircleCkHolder 0 α (circleAngularDeriv^[κ] f)
  | 0, _, _, hf => hf
  | m + 1, _, _, hf => by
    rw [Function.iterate_succ_apply]
    exact isCircleCkHolder_zero_iterate_angularDeriv hf.deriv_angular

/-- Weighted Bernstein summability for $C^{\kappa,\alpha}(\mathbb{T})$ (`κ : ℕ`, `1 / 2 < α`):
the family `k ↦ |k| ^ κ * ‖circleFourierCoeff f k‖` is summable on `ℤ`. -/
theorem summable_pow_mul_norm_circleFourierCoeff (κ : ℕ) {α : ℝ} (hα : 1 / 2 < α)
    {f : ℂ → ℂ} (hf : IsCircleCkHolder κ α f) :
    Summable (fun k : ℤ ↦ |(k : ℝ)| ^ κ * ‖circleFourierCoeff f k‖) :=
  (summable_norm_circleFourierCoeff hα (isCircleCkHolder_zero_iterate_angularDeriv hf)).congr
    (norm_circleFourierCoeff_iterate_angularDeriv κ hf.1)

/-- Homogeneous weighted Bernstein $\ell^1$ inequality (`1 ≤ κ`, `1 / 2 < α`): since the `0`-th
Fourier mode of `circleAngularDeriv^[κ] f` vanishes when `1 ≤ κ`, there exists `C > 0` independent
of `κ` and `f` such that
`∑' k : ℤ, |k| ^ κ * ‖circleFourierCoeff f k‖ ≤ C * circleHolderSeminorm α (D_τ^[κ] f)`. -/
theorem exists_tsum_pow_mul_norm_circleFourierCoeff_le_holderSeminorm {κ : ℕ} (hκ : 1 ≤ κ)
    {α : ℝ} (hα : 1 / 2 < α) :
    ∃ C > (0 : ℝ), ∀ f : ℂ → ℂ, IsCircleCkHolder κ α f →
      (∑' k : ℤ, |(k : ℝ)| ^ κ * ‖circleFourierCoeff f k‖) ≤
        C * circleHolderSeminorm α (circleAngularDeriv^[κ] f) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_tsum_norm_circleFourierCoeff_le hα
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  have hbd := (hC (circleAngularDeriv^[κ] f) (isCircleCkHolder_zero_iterate_angularDeriv hf)).2
  have hzero : ‖circleFourierCoeff (circleAngularDeriv^[κ] f) 0‖ = 0 := by
    rw [norm_circleFourierCoeff_iterate_angularDeriv κ hf.1 0, Int.cast_zero, abs_zero,
      zero_pow (by omega), zero_mul]
  rw [hzero, zero_add] at hbd
  simpa only [norm_circleFourierCoeff_iterate_angularDeriv κ hf.1] using hbd

/-- Total-norm weighted Bernstein $\ell^1$ inequality for $C^{\kappa,\alpha}(\mathbb{T})$
(`κ : ℕ`, `1 / 2 < α`): there exists `C > 0` such that
`∑' k : ℤ, |k| ^ κ * ‖circleFourierCoeff f k‖ ≤ C * circleCkHolderNorm κ α f`. -/
theorem exists_tsum_pow_mul_norm_circleFourierCoeff_le (κ : ℕ) {α : ℝ} (hα : 1 / 2 < α) :
    ∃ C > (0 : ℝ), ∀ f : ℂ → ℂ, IsCircleCkHolder κ α f →
      (∑' k : ℤ, |(k : ℝ)| ^ κ * ‖circleFourierCoeff f k‖) ≤
        C * circleCkHolderNorm κ α f := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_tsum_norm_circleFourierCoeff_le hα
  refine ⟨1 + C₀, by positivity, fun f hf ↦ ?_⟩
  have h0_hol := isCircleCkHolder_zero_iterate_angularDeriv hf
  have hbd := (hC₀ (circleAngularDeriv^[κ] f) h0_hol).2
  have hzero_le : ‖circleFourierCoeff (circleAngularDeriv^[κ] f) 0‖ ≤ circleCkHolderNorm κ α f :=
    (norm_circleFourierCoeff_le_circleSupNorm h0_hol.1.continuous 0).trans
      (circleSupNorm_iterate_le_circleCkHolderNorm le_rfl α f)
  have hsemi_le : circleHolderSeminorm α (circleAngularDeriv^[κ] f) ≤ circleCkHolderNorm κ α f :=
    circleHolderSeminorm_iterate_le_circleCkHolderNorm κ α f
  have htot : (∑' k : ℤ, ‖circleFourierCoeff (circleAngularDeriv^[κ] f) k‖) ≤
      (1 + C₀) * circleCkHolderNorm κ α f :=
    (hbd.trans (add_le_add hzero_le
      (mul_le_mul_of_nonneg_left hsemi_le hC₀_pos.le))).trans_eq (by ring)
  simpa only [norm_circleFourierCoeff_iterate_angularDeriv κ hf.1] using htot

/-! ### 3. Pointwise Fourier Series Inversion on $\mathbb{T}$ -/

/-- **Pointwise Laurent Fourier inversion** on `Metric.sphere (0 : ℂ) 1` (`1 / 2 < α`): for every
`f ∈ C^{0,α}(𝕋)` and `ζ ∈ Metric.sphere (0 : ℂ) 1`, the Laurent Fourier series
`k ↦ circleFourierCoeff f k * ζ ^ k` sums unconditionally to `f ζ`. -/
theorem hasSum_circleFourierCoeff_mul_zpow {α : ℝ} (hα : 1 / 2 < α) {f : ℂ → ℂ}
    (hf : IsCircleCkHolder 0 α f) {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    HasSum (fun k : ℤ ↦ circleFourierCoeff f k * ζ ^ k) (f ζ) := by
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
  have hcont : Continuous (fun t : ℝ ↦ f (Complex.exp (Complex.I * t))) := hf.1.continuous
  set fc : C(AddCircle (2 * Real.pi), ℂ) := circleToAddCircle f hcont
  have hsum_fc : Summable (fourierCoeff (⇑fc)) :=
    .of_norm ((summable_norm_circleFourierCoeff hα hf).congr fun k ↦ by
      rw [circleFourierCoeff_eq_fourierCoeff f hcont k])
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_fc (θ : AddCircle (2 * Real.pi))
  rw [circleToAddCircle_coe] at hpt
  refine hpt.congr_fun fun k ↦ ?_
  rw [← circleFourierCoeff_eq_fourierCoeff f hcont k, fourier_two_pi_coe_eq_exp_I, smul_eq_mul,
    ← Complex.exp_int_mul]
  congr 2; ring

/-- Exponential form of unconditional pointwise Fourier inversion on `𝕋` (`1 / 2 < α`). -/
theorem hasSum_circleFourierCoeff_mul_exp {α : ℝ} (hα : 1 / 2 < α) {f : ℂ → ℂ}
    (hf : IsCircleCkHolder 0 α f) (θ : ℝ) :
    HasSum (fun k : ℤ ↦ circleFourierCoeff f k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
      (f (Complex.exp (Complex.I * (θ : ℂ)))) := by
  refine (hasSum_circleFourierCoeff_mul_zpow hα hf (exp_I_mem_sphere θ)).congr_fun fun k ↦ ?_
  rw [← Complex.exp_int_mul]; congr 2; ring

/-- `tsum` identity for pointwise exponential Fourier inversion on `𝕋` (`1 / 2 < α`). -/
theorem tsum_circleFourierCoeff_mul_exp {α : ℝ} (hα : 1 / 2 < α) {f : ℂ → ℂ}
    (hf : IsCircleCkHolder 0 α f) (θ : ℝ) :
    (∑' k : ℤ, circleFourierCoeff f k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      f (Complex.exp (Complex.I * (θ : ℂ))) :=
  (hasSum_circleFourierCoeff_mul_exp hα hf θ).tsum_eq

/-! ### 4. Non-Vacuity and Continuity-Necessity Witnesses -/

private lemma one_le_norm_two_sub_of_mem_sphere {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    1 ≤ ‖(2 : ℂ) - ζ‖ := by
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  have htri := norm_sub_norm_le (2 : ℂ) ζ
  rw [Complex.norm_ofNat, hζ] at htri
  linarith

private lemma two_sub_ne_zero_of_mem_sphere {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    (2 : ℂ) - ζ ≠ 0 := by
  intro h0
  have h1 := one_le_norm_two_sub_of_mem_sphere hζ
  rw [h0, norm_zero] at h1
  linarith

/-- Non-polynomial Lipschitz witness: the rational function `z ↦ (2 - z)⁻¹` belongs to
`C^{0,1}(𝕋)`. -/
theorem isCircleCkHolder_inv_two_sub :
    IsCircleCkHolder 0 1 (fun z : ℂ ↦ (2 - z)⁻¹) := by
  rw [isCircleCkHolder_iff]
  refine ⟨contDiff_zero.mpr ?_, 1, zero_le_one, fun ζ hζ η hη ↦ ?_⟩
  · exact Continuous.inv₀ (continuous_const.sub
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      fun θ ↦ two_sub_ne_zero_of_mem_sphere (exp_I_mem_sphere θ)
  · simp only [Function.iterate_zero, id_eq, one_mul, Real.rpow_one]
    have hζ0 := two_sub_ne_zero_of_mem_sphere hζ
    have hη0 := two_sub_ne_zero_of_mem_sphere hη
    have hdiff : ((2 : ℂ) - ζ)⁻¹ - ((2 : ℂ) - η)⁻¹ =
        (ζ - η) / (((2 : ℂ) - ζ) * ((2 : ℂ) - η)) := by
      field_simp [hζ0, hη0]; ring
    rw [hdiff, norm_div, norm_mul]
    have hden : 1 ≤ ‖(2 : ℂ) - ζ‖ * ‖(2 : ℂ) - η‖ := by
      nlinarith [one_le_norm_two_sub_of_mem_sphere hζ, one_le_norm_two_sub_of_mem_sphere hη]
    exact div_le_self (norm_nonneg _) hden

private lemma circleFourierCoeff_finset_sum {ι : Type*} (S : Finset ι) (a : ι → ℂ) (m : ι → ℤ)
    (k : ℤ) :
    circleFourierCoeff (fun z : ℂ ↦ ∑ i ∈ S, a i * z ^ m i) k =
      ∑ i ∈ S, a i * circleFourierCoeff (fun z : ℂ ↦ z ^ m i) k := by
  rw [circleFourierCoeff_def]
  have hint (i : ι) : IntervalIntegrable
      (fun θ : ℝ ↦ a i * ((Complex.exp (Complex.I * θ)) ^ m i *
        Complex.exp (-Complex.I * (k : ℂ) * θ))) volume 0 (2 * Real.pi) := by
    have heq : (fun θ : ℝ ↦ a i * ((Complex.exp (Complex.I * θ)) ^ m i *
          Complex.exp (-Complex.I * (k : ℂ) * θ))) =
        fun θ : ℝ ↦ a i * (Complex.exp ((m i : ℂ) * (Complex.I * θ)) *
          Complex.exp (-Complex.I * (k : ℂ) * θ)) := by
      ext θ; rw [← Complex.exp_int_mul]
    rw [heq]; exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hrew : (fun θ : ℝ ↦ (∑ i ∈ S, a i * (Complex.exp (Complex.I * θ)) ^ m i) *
        Complex.exp (-Complex.I * (k : ℂ) * θ)) =
      fun θ : ℝ ↦ ∑ i ∈ S, a i * ((Complex.exp (Complex.I * θ)) ^ m i *
        Complex.exp (-Complex.I * (k : ℂ) * θ)) := by
    ext θ; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [hrew, intervalIntegral.integral_finsetSum fun i _ ↦ hint i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, circleFourierCoeff_def]; ring

/-- Exact nonnegative-frequency Fourier coefficients of `z ↦ (2 - z)⁻¹`: for every `n : ℕ`,
`circleFourierCoeff (fun z ↦ (2 - z)⁻¹) n = 2 ^ (-(n + 1 : ℤ))`. -/
theorem circleFourierCoeff_inv_two_sub_nat (n : ℕ) :
    circleFourierCoeff (fun z : ℂ ↦ (2 - z)⁻¹) n = (2 : ℂ) ^ (-(n + 1 : ℤ)) := by
  set f : ℂ → ℂ := fun z ↦ (2 - z)⁻¹
  have hf_cont : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) :=
    isCircleCkHolder_inv_two_sub.1.continuous
  have hbd_N (N : ℕ) (hN : n < N) :
      ‖circleFourierCoeff f n - (2 : ℂ) ^ (-(n + 1 : ℤ))‖ ≤ (1 / 2 : ℝ) ^ N := by
    set P : ℂ → ℂ := fun z ↦ ∑ m ∈ Finset.range N, (2 : ℂ) ^ (-(m + 1 : ℤ)) * z ^ (m : ℤ)
    have hP_cont : Continuous (fun θ : ℝ ↦ P (Complex.exp (Complex.I * θ))) := by
      dsimp only [P]
      have heq : (fun θ : ℝ ↦ ∑ m ∈ Finset.range N,
            (2 : ℂ) ^ (-(m + 1 : ℤ)) * (Complex.exp (Complex.I * θ)) ^ (m : ℤ)) =
          fun θ : ℝ ↦ ∑ m ∈ Finset.range N,
            (2 : ℂ) ^ (-(m + 1 : ℤ)) * Complex.exp (((m : ℤ) : ℂ) * (Complex.I * θ)) := by
        ext θ; exact Finset.sum_congr rfl fun m _ ↦ by rw [← Complex.exp_int_mul]
      rw [heq]; fun_prop
    have hP_fc : circleFourierCoeff P n = (2 : ℂ) ^ (-(n + 1 : ℤ)) := by
      dsimp only [P]
      rw [circleFourierCoeff_finset_sum (Finset.range N)
        (fun m : ℕ ↦ (2 : ℂ) ^ (-(m + 1 : ℤ))) (fun m : ℕ ↦ (m : ℤ)) (n : ℤ)]
      simp_rw [circleFourierCoeff_zpow]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        have hne : (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast hmn.symm
        simp [hne]
      · intro hnN; exact absurd (Finset.mem_range.mpr hN) hnN
    rw [← hP_fc]
    have hsub_fc : circleFourierCoeff f n - circleFourierCoeff P n =
        circleFourierCoeff (fun z ↦ f z - P z) n := by
      rw [circleFourierCoeff_eq_fourierCoeff f hf_cont n,
        circleFourierCoeff_eq_fourierCoeff P hP_cont n,
        circleFourierCoeff_eq_fourierCoeff (fun z ↦ f z - P z) (hf_cont.sub hP_cont) n,
        ← fourierCoeff_sub_continuous (circleToAddCircle f hf_cont)
          (circleToAddCircle P hP_cont) n]
      congr 1
      ext x; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      change (circleToAddCircle f hf_cont (θ : AddCircle (2 * Real.pi)) -
          circleToAddCircle P hP_cont (θ : AddCircle (2 * Real.pi))) =
        circleToAddCircle (fun z ↦ f z - P z) (hf_cont.sub hP_cont) (θ : AddCircle (2 * Real.pi))
      rw [circleToAddCircle_coe, circleToAddCircle_coe, circleToAddCircle_coe]
    rw [hsub_fc]
    refine (norm_circleFourierCoeff_le_circleSupNorm (hf_cont.sub hP_cont) n).trans
      (circleSupNorm_le fun ζ hζ ↦ ?_)
    have hζ_norm : ‖ζ‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hζ
    have hζ0 : (2 : ℂ) - ζ ≠ 0 := two_sub_ne_zero_of_mem_sphere hζ
    have hgeom : f ζ - P ζ = (ζ / 2) ^ N / (2 - ζ) := by
      dsimp only [f, P]
      have hterm : ∑ m ∈ Finset.range N, (2 : ℂ) ^ (-(m + 1 : ℤ)) * ζ ^ (m : ℤ) =
          (2 : ℂ)⁻¹ * ∑ m ∈ Finset.range N, (ζ / 2) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [zpow_natCast, div_pow, show -(m + 1 : ℤ) = -1 - (m : ℤ) by ring,
          zpow_sub₀ two_ne_zero, zpow_neg_one, zpow_natCast]
        ring
      rw [hterm, eq_div_iff hζ0, sub_mul, inv_mul_cancel₀ hζ0]
      have hmul : (2 : ℂ)⁻¹ * (∑ m ∈ Finset.range N, (ζ / 2) ^ m) * (2 - ζ) =
          (∑ m ∈ Finset.range N, (ζ / 2) ^ m) * (1 - ζ / 2) := by ring
      rw [hmul, geom_sum_mul_neg]; ring
    rw [hgeom, norm_div, norm_pow, norm_div, hζ_norm, Complex.norm_ofNat]
    exact div_le_self (by positivity) (one_le_norm_two_sub_of_mem_sphere hζ)
  have htend : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hle0 : ‖circleFourierCoeff f n - (2 : ℂ) ^ (-(n + 1 : ℤ))‖ ≤ 0 :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨n + 1, fun N hN ↦ hbd_N N (by omega)⟩)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- `z ↦ (2 - z)⁻¹` is not a Laurent polynomial of degree `≤ M` for any `M : ℕ`. -/
theorem not_isLaurentPolyOfDegLe_inv_two_sub (M : ℕ) :
    ¬ IsLaurentPolyOfDegLe M (fun z : ℂ ↦ (2 - z)⁻¹) := by
  intro hpoly
  set f : ℂ → ℂ := fun z ↦ (2 - z)⁻¹
  have hf_eq : ∀ θ : ℝ, laurentFourierTrunc M f (Complex.exp (Complex.I * θ)) =
      f (Complex.exp (Complex.I * θ)) := fun θ ↦
    laurentFourierTrunc_eq_id_of_laurentPoly le_rfl hpoly (Complex.exp_ne_zero _)
  have hfc_eq : circleFourierCoeff (laurentFourierTrunc M f) (M + 1 : ℕ) =
      circleFourierCoeff f (M + 1 : ℕ) := by
    rw [circleFourierCoeff_def, circleFourierCoeff_def]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hf_eq θ]
  have hfc_zero : circleFourierCoeff (laurentFourierTrunc M f) (M + 1 : ℕ) = 0 := by
    rw [laurentFourierTrunc_def,
      circleFourierCoeff_finset_sum (Finset.Icc (-(M : ℤ)) M) (circleFourierCoeff f)
        (fun k : ℤ ↦ k) ((M + 1 : ℕ) : ℤ)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [circleFourierCoeff_zpow, ite_eq_right (by have := Finset.mem_Icc.mp hk; omega), mul_zero]
  rw [hfc_zero, circleFourierCoeff_inv_two_sub_nat (M + 1)] at hfc_eq
  exact zpow_ne_zero _ two_ne_zero hfc_eq.symm

/-- Non-vacuity witness: `z ↦ (2 - z)⁻¹` has absolutely summable unit-circle Fourier
coefficients. -/
theorem summable_norm_circleFourierCoeff_inv_two_sub :
    Summable (fun k : ℤ ↦ ‖circleFourierCoeff (fun z : ℂ ↦ (2 - z)⁻¹) k‖) :=
  summable_norm_circleFourierCoeff (by norm_num : (1 : ℝ) / 2 < 1) isCircleCkHolder_inv_two_sub

/-- **Continuity necessity** for absolutely convergent Fourier inversion on `𝕋`: if `f : ℂ → ℂ`
has `Summable (fun k : ℤ ↦ ‖circleFourierCoeff f k‖)` and its Laurent Fourier series converges
pointwise to `f ζ` at every `ζ ∈ Metric.sphere (0 : ℂ) 1`, then `f` is continuous on
`Metric.sphere (0 : ℂ) 1`. -/
theorem continuousOn_sphere_of_summable_norm_circleFourierCoeff {f : ℂ → ℂ}
    (hsum : Summable (fun k : ℤ ↦ ‖circleFourierCoeff f k‖))
    (hinv : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      HasSum (fun k : ℤ ↦ circleFourierCoeff f k * ζ ^ k) (f ζ)) :
    ContinuousOn f (Metric.sphere (0 : ℂ) 1) := by
  have htsum_cont : ContinuousOn
      (fun ζ : ℂ ↦ ∑' k : ℤ, circleFourierCoeff f k * ζ ^ k) (Metric.sphere (0 : ℂ) 1) := by
    refine continuousOn_tsum (fun k ↦ continuousOn_const.mul (continuousOn_zpow₀ k |>.mono ?_))
      hsum (fun k ζ hζ ↦ ?_)
    · intro ζ hζ; rw [Set.mem_compl_singleton_iff]
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      rintro rfl; simp at hζ
    · rw [Metric.mem_sphere, dist_zero_right] at hζ
      rw [norm_mul, norm_zpow, hζ, one_zpow, mul_one]
  exact htsum_cont.congr fun ζ hζ ↦ (hinv ζ hζ).tsum_eq.symm

private lemma exp_I_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 := by
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hI : (θ : ℂ) * Complex.I = ((m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    calc (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
      _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      _ = ((m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hreal : θ = (m : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hI)
  rcases le_or_gt m 0 with hm0 | hm0
  · have hle : (m : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hm0) Real.two_pi_pos.le
    linarith [hθ.1]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hge : 2 * Real.pi ≤ (m : ℝ) * (2 * Real.pi) := by nlinarith [Real.two_pi_pos]
    linarith [hθ.2]

/-- Every unit-circle Fourier coefficient of the singleton indicator `Set.indicator {(1 : ℂ)} 1`
vanishes. -/
theorem circleFourierCoeff_indicator_singleton_one (k : ℤ) :
    circleFourierCoeff (Set.indicator {(1 : ℂ)} 1) k = 0 := by
  rw [circleFourierCoeff_def]
  have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      (Set.indicator {(1 : ℂ)} (1 : ℂ → ℂ) (Complex.exp (Complex.I * θ)) *
        Complex.exp (-Complex.I * (k : ℂ) * θ)) = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (2 * Real.pi))] with θ hne hθ
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
    have hne1 : Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 :=
      exp_I_ne_one_of_mem_Ioo ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne1), zero_mul]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero, mul_zero]

/-- Continuity-necessity / non-tautology witness: despite having identically zero (hence absolutely
summable) Fourier coefficients, `Set.indicator {(1 : ℂ)} 1` does not admit pointwise Fourier
inversion at every point of `Metric.sphere (0 : ℂ) 1`. -/
theorem not_forall_hasSum_circleFourierCoeff_indicator_one :
    ¬ ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      HasSum (fun k : ℤ ↦ circleFourierCoeff (Set.indicator {(1 : ℂ)} 1) k * ζ ^ k)
        (Set.indicator {(1 : ℂ)} 1 ζ) := by
  intro hinv
  have hsum : Summable (fun k : ℤ ↦ ‖circleFourierCoeff (Set.indicator {(1 : ℂ)} 1) k‖) := by
    simp only [circleFourierCoeff_indicator_singleton_one, norm_zero]
    exact summable_zero
  have hcont := continuousOn_sphere_of_summable_norm_circleFourierCoeff hsum hinv
  have h1_mem : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have htend_θ : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_ζ : Tendsto (fun n : ℕ ↦ Complex.exp (Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)))
      atTop (𝓝[Metric.sphere (0 : ℂ) 1] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ exp_I_mem_sphere (1 / ((n : ℝ) + 1)))
    have hexp_cont : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
    have hcomp := (hexp_cont.tendsto 0).comp htend_θ
    simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using hcomp
  have htend_val := (hcont 1 h1_mem).tendsto.comp htend_ζ
  simp only [Set.indicator_of_mem (Set.mem_singleton (1 : ℂ)), Pi.one_apply] at htend_val
  have hev_zero : ∀ n : ℕ, (Set.indicator {(1 : ℂ)} (1 : ℂ → ℂ))
      (Complex.exp (Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))) = 0 := fun n ↦ by
    have hmem : 1 / ((n : ℝ) + 1) ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      refine ⟨by positivity, ?_⟩
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [Real.two_le_pi]
    exact Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (exp_I_ne_one_of_mem_Ioo hmem)) _
  have h01 : (0 : ℂ) = 1 :=
    tendsto_nhds_unique (by simpa only [Function.comp_def, hev_zero] using tendsto_const_nhds)
      htend_val
  exact zero_ne_one h01

end Fourier
