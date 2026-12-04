module

public import PaperLib.NumberTheory.JensenPolynomial.ModularCumulants
public import PaperLib.NumberTheory.ModularForms.HalfWeightEta
public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic

/-!
# Partition Jensen Polynomials, Hardy--Ramanujan Asymptotics, and Modular Instantiations

This module instantiates the weakly holomorphic modular-form saddle-point and Jensen-polynomial
framework on the reciprocal Dedekind eta function $\eta(\tau)^{-1}$ of weight $-1/2$ and polar order
$1/24$ (whose Fourier coefficients are the integer partition numbers
$p(n) = \mathrm{card}(\mathrm{Partition}\,n)$) and on the weight-$(-2)$ modular form
$E_4(\tau) E_6(\tau) / \Delta(\tau)$ (which exhibits $s_S = -1$ and eventually negative Fourier
coefficients).

## Main Definitions

* `partitionShiftA`: canonical two-term logarithmic shift sequence
  $A_p(n) = \frac{2\pi}{\sqrt{24n - 1}} - \frac{24}{24n - 1}$ for $p(n)$.
* `partitionDelta`: canonical two-term Gaussian scale sequence
  $\delta_p(n) = \sqrt{\frac{12\pi}{(24n - 1)^{3/2}} - \frac{288}{(24n - 1)^2}}$ for $p(n)$.

## Main Results

* `ModularForm.inv_eta_smul_S`, `ModularForm.isWeaklyHolomorphicSL2Z_inv_eta`,
  `ModularForm.sMultiplierSign_inv_eta`: Dedekind's $S$-transformation
  $\eta(-1/\tau)^{-1} = (-i\tau)^{-1/2} \eta(\tau)^{-1}$ and `IsWeaklyHolomorphicSL2Z` structure
  with $k = -1/2$, $m = 1/24$, and $s_S = 1$.
* `tendsto_card_partition_div_hardyRamanujan`: the Hardy--Ramanujan asymptotic equivalence
  $p(n) \sim \frac{1}{4 n \sqrt{3}} \exp(\pi \sqrt{2 n / 3})$.
* `eventually_isHyperbolic_jensenPoly_partition`: eventual hyperbolicity of the partition Jensen
  polynomials $J_p^{d, n}(X)$ for every degree $d \ge 1$.
* `partitionShiftA_eq_modularShiftA`, `partitionDelta_eq_modularDelta`,
  `tendstoUniformlyOn_renormalizedJensenPoly_partition`: locally uniform convergence
  $\widehat{J}_p^{d, n}(X) \to H_d(X)$ on compact subsets of $\mathbb{R}$.
* `ModularForm.isWeaklyHolomorphicSL2Z_e4MulE6DivDiscriminant`,
  `ModularForm.sMultiplierSign_e4MulE6DivDiscriminant`,
  `ModularForm.eventually_isHyperbolic_jensenPoly_e4MulE6DivDeltaCoeff`: weight-$(-2)$ modular
  instantiation with $s_S = -1$.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Manifold MatrixGroups Modular ModularForm ModularGroup Polynomial Real UpperHalfPlane

/-! ### 1. Leading One-Term Modular Renormalization -/

namespace UpperHalfPlane

/-- Perturbation bound `modularShiftA k m - modularShiftALead m = o(modularDeltaLead m)`. -/
theorem isLittleO_modularShiftA_sub_modularShiftALead (k : ℝ) {m : ℝ} (hm : 0 < m) :
    (fun n : ℕ ↦ modularShiftA k m n - modularShiftALead m n) =o[atTop] modularDeltaLead m := by
  have hO : (fun n : ℕ ↦ modularShiftA k m n - modularShiftALead m n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * Real.pi * m ^ (3 / 2 : ℝ) + |2 * k - 3| / 2, ?_⟩
    filter_upwards [eventually_gt_atTop (Nat.ceil (2 * m) + 1)] with n hn
    have h2m : 2 * m < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil (2 * m)) (by exact_mod_cast (by omega : Nat.ceil (2 * m) < n))
    have hu : (n : ℝ) / 2 ≤ (n : ℝ) - m := by linarith
    have hu_pos : 0 < (n : ℝ) - m := by linarith
    have hn_pos : 0 < (n : ℝ) := by linarith
    rw [modularShiftA_def, modularShiftALead_def, Real.sqrt_div hm.le, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.rpow_neg_one]
    have hdiff_sqrt : |2 * Real.pi * Real.sqrt m / Real.sqrt ((n : ℝ) - m) -
        2 * Real.pi * (Real.sqrt m / Real.sqrt (n : ℝ))| ≤
        4 * Real.pi * m ^ (3 / 2 : ℝ) * (n : ℝ)⁻¹ := by
      have hid : 2 * Real.pi * Real.sqrt m / Real.sqrt ((n : ℝ) - m) -
          2 * Real.pi * (Real.sqrt m / Real.sqrt (n : ℝ)) =
          2 * Real.pi * Real.sqrt m * m /
            (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - m) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - m))) := by
        have hs1 : Real.sqrt ((n : ℝ) - m) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        have hs2 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hs_sum : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - m) ≠ 0 := by positivity
        field_simp [hs1, hs2, hs_sum]
        have hsq1 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have hsq2 : Real.sqrt ((n : ℝ) - m) ^ 2 = (n : ℝ) - m := Real.sq_sqrt hu_pos.le
        nlinarith
      rw [hid, abs_of_nonneg (by positivity)]
      have hden_ge : (n : ℝ) * Real.sqrt (n : ℝ) / 2 ≤
          Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - m) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - m)) := by
        have hsu : Real.sqrt ((n : ℝ) - m) ≥ Real.sqrt ((n : ℝ) / 2) := Real.sqrt_le_sqrt hu
        have hsum_ge : Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - m) :=
          le_add_of_nonneg_right (Real.sqrt_nonneg _)
        have hprod1 : Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - m) * Real.sqrt (n : ℝ) =
            (n : ℝ) * Real.sqrt ((n : ℝ) - m) := by
          rw [mul_right_comm, ← sq, Real.sq_sqrt hn_pos.le]
        have hhalf : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt ((n : ℝ) / 2) := by
          rw [Real.sqrt_div hn_pos.le]
          refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr two_pos) ?_
          have : Real.sqrt 2 ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt two_pos.le]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        calc
          (n : ℝ) * Real.sqrt (n : ℝ) / 2 = (n : ℝ) * (Real.sqrt (n : ℝ) / 2) := by ring
          _ ≤ (n : ℝ) * Real.sqrt ((n : ℝ) - m) :=
              mul_le_mul_of_nonneg_left (hhalf.trans hsu) hn_pos.le
          _ = Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - m) * Real.sqrt (n : ℝ) := hprod1.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      have hm32 : Real.sqrt m * m = m ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show m ^ (1 / 2 : ℝ) * m = m ^ (1 / 2 : ℝ) * m ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hm]
        norm_num
      have hn1 : 1 ≤ Real.sqrt (n : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
      calc
        2 * Real.pi * Real.sqrt m * m /
            (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - m) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - m)))
          ≤ (2 * Real.pi * m ^ (3 / 2 : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ) / 2) := by
            rw [mul_assoc (2 * Real.pi), hm32]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 4 * Real.pi * m ^ (3 / 2 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ ≤ 4 * Real.pi * m ^ (3 / 2 : ℝ) / ((n : ℝ) * 1) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hn_pos one_pos)
              (mul_le_mul_of_nonneg_left hn1 hn_pos.le)
        _ = 4 * Real.pi * m ^ (3 / 2 : ℝ) * (n : ℝ)⁻¹ := by ring
    have hterm2 : |(2 * k - 3) / (4 * ((n : ℝ) - m))| ≤ (|2 * k - 3| / 2) * (n : ℝ)⁻¹ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * ((n : ℝ) - m))]
      calc
        |2 * k - 3| / (4 * ((n : ℝ) - m)) ≤ |2 * k - 3| / (4 * ((n : ℝ) / 2)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
        _ = (|2 * k - 3| / 2) * (n : ℝ)⁻¹ := by ring
    calc
      |2 * Real.pi * Real.sqrt m / Real.sqrt ((n : ℝ) - m) +
          (2 * k - 3) / (4 * ((n : ℝ) - m)) -
          2 * Real.pi * (Real.sqrt m / Real.sqrt (n : ℝ))|
        = |(2 * Real.pi * Real.sqrt m / Real.sqrt ((n : ℝ) - m) -
            2 * Real.pi * (Real.sqrt m / Real.sqrt (n : ℝ))) +
            (2 * k - 3) / (4 * ((n : ℝ) - m))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have ho : (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) =o[atTop] modularDeltaLead m := by
    let C_m : ℝ := Real.sqrt (Real.pi / 2) * m ^ (1 / 4 : ℝ)
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have h0 : Tendsto (fun n : ℕ ↦ C_m⁻¹ * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop).const_mul C_m⁻¹
        rw [mul_zero] at h1
        exact h1.congr fun _ ↦ rfl
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
      change C_m⁻¹ * (n : ℝ) ^ (-(1 / 4 : ℝ)) = _
      have hCm_ne : C_m ≠ 0 := by dsimp [C_m]; positivity
      have hn1_ne : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      rw [modularDeltaLead_def, show Real.sqrt (Real.pi / 2) * m ^ (1 / 4 : ℝ) = C_m from rfl]
      field_simp [hCm_ne, hn1_ne]
      rw [← Real.rpow_add hn0]
      norm_num
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact False.elim ((modularDeltaLead_pos hm hn).ne' h0)
  exact hO.trans_isLittleO ho

/-- Coefficientwise convergence $\widehat{J}_c^{d, n}(X) \to H_d(X)$ under the leading one-term
renormalization `(exp ∘ modularShiftALead m, modularDeltaLead m)` for every $d \ge 1$. -/
theorem IsWeaklyHolomorphicSL2Z.tendsto_coeff_renormalizedJensenPoly_lead
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (Polynomial.renormalizedJensenPoly c
          (fun r ↦ Real.exp (modularShiftALead m r)) (modularDeltaLead m) d n).coeff j)
      atTop (𝓝 ((Polynomial.jensenHermite d).coeff j)) := by
  have hm := hf.pole_pos
  exact Polynomial.tendsto_coeff_renormalizedJensenPoly_of_perturbation
    (Q := Polynomial.jensenHermite d) (Polynomial.natDegree_jensenHermite d).le
    hf.eventually_fourier_coeff_ne_zero
    ((eventually_ge_atTop 1).mono fun _ hn ↦ (modularDeltaLead_pos hm hn).ne')
    ((eventually_modularDelta_pos k hm).mono fun _ h ↦ h.ne')
    (tendsto_modularDeltaLead_zero m)
    (tendsto_modularDelta_div_modularDeltaLead k hm)
    (isLittleO_modularShiftA_sub_modularShiftALead k hm)
    (hf.tendsto_coeff_renormalizedJensenPoly hd) j

/-- Locally uniform convergence $\widehat{J}_c^{d, n}(X) \to H_d(X)$ on compact subsets of
$\mathbb{R}$ under the leading one-term renormalization
`(exp ∘ modularShiftALead m, modularDeltaLead m)`. -/
theorem IsWeaklyHolomorphicSL2Z.tendstoUniformlyOn_renormalizedJensenPoly_lead
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) {d : ℕ} (hd : 1 ≤ d) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (x : ℝ) ↦
        (Polynomial.renormalizedJensenPoly c
          (fun r ↦ Real.exp (modularShiftALead m r)) (modularDeltaLead m) d n).eval x)
      (fun x : ℝ ↦ (Polynomial.jensenHermite d).eval x) atTop K :=
  Polynomial.tendstoUniformlyOn_eval_of_tendsto_coeff_real
    (fun n ↦ Polynomial.natDegree_renormalizedJensenPoly_le _ _ _ d n)
    (Polynomial.natDegree_jensenHermite d).le
    (fun j _ ↦ hf.tendsto_coeff_renormalizedJensenPoly_lead hd j) hK

end UpperHalfPlane

/-! ### 2. Reciprocal Dedekind Eta Function $\eta(\tau)^{-1}$ as a Modular Form -/

namespace ModularForm

/-- Dedekind's $S$-transformation for the reciprocal eta function on $\mathbb{H}$:
$$\eta(-1 / \tau)^{-1} = (-i \tau)^{-1/2} \, \eta(\tau)^{-1}.$$ -/
theorem inv_eta_smul_S (τ : ℍ) :
    (η ((ModularGroup.S • τ : ℍ) : ℂ))⁻¹ =
      (-Complex.I * (τ : ℂ)) ^ ((-1 / 2 : ℝ) : ℂ) * (η τ)⁻¹ := by
  have hc_pow : ∀ z : ℍ,
      (-Complex.I * (z : ℂ)) ^ (-(1 / 2 : ℂ)) =
        (-Complex.I) ^ (-(1 / 2 : ℂ)) * (z : ℂ) ^ (-(1 / 2 : ℂ)) := by
    intro z
    have harg_I : Complex.arg (-Complex.I) = -(Real.pi / 2) := Complex.arg_neg_I
    have harg0 : 0 ≤ Complex.arg (z : ℂ) := Complex.arg_nonneg_iff.mpr z.im_pos.le
    have harg_pi : Complex.arg (z : ℂ) < Real.pi :=
      Complex.arg_lt_pi_iff.mpr (Or.inr z.im_pos.ne')
    have hlog : Complex.log (-Complex.I * (z : ℂ)) =
        Complex.log (-Complex.I) + Complex.log (z : ℂ) :=
      Complex.log_mul (neg_ne_zero.mpr Complex.I_ne_zero) z.ne_zero
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hne : -Complex.I * (z : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) z.ne_zero
    rw [Complex.cpow_def_of_ne_zero hne,
      Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),
      Complex.cpow_def_of_ne_zero z.ne_zero, hlog, add_mul, Complex.exp_add]
  have hS10 : ModularGroup.S 1 0 ≠ 0 := by decide
  let c_S : ℂ := Derivative.etaInvMultiplier ModularGroup.S * ((-Complex.I) ^ (-(1 / 2 : ℂ)))⁻¹
  have hrel : ∀ z : ℍ,
      (η ((ModularGroup.S • z : ℍ) : ℂ))⁻¹ =
        c_S * (-Complex.I * (z : ℂ)) ^ (-(1 / 2 : ℂ)) * (η z)⁻¹ := by
    intro z
    rw [Derivative.inv_eta_SL_smul ModularGroup.S z,
      Derivative.etaHalfWeightFactor_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hS10 h),
      ModularGroup.denom_S, hc_pow z]
    have hI_ne : (-Complex.I) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)]
      exact Complex.exp_ne_zero _
    dsimp [c_S]
    field_simp [hI_ne]
  have hc_one : c_S = 1 := by
    have hI_smul : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
      ext
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_I,
        inv_neg, Complex.inv_I, neg_neg]
    have hsp := hrel UpperHalfPlane.I
    rw [hI_smul, UpperHalfPlane.coe_I, show -Complex.I * Complex.I = (1 : ℂ) by simp,
      Complex.one_cpow, mul_one] at hsp
    have hη_ne : (η (UpperHalfPlane.I : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (eta_ne_zero UpperHalfPlane.I.2)
    exact mul_right_cancel₀ hη_ne (by simpa [one_mul] using hsp.symm)
  have hcast : ((-1 / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) := by push_cast; ring
  rw [hcast, hrel τ, hc_one, one_mul]

/-- The reciprocal Dedekind eta function $\tau \mapsto \eta(\tau)^{-1}$ is a weakly holomorphic
modular form of weight $-1/2$ and polar order $1/24$ on $\mathrm{SL}_2(\mathbb{Z})$ with unitary
multiplier system and Fourier coefficients $c(n) = \mathrm{card}(\mathrm{Partition}\,n)$. -/
theorem isWeaklyHolomorphicSL2Z_inv_eta :
    UpperHalfPlane.IsWeaklyHolomorphicSL2Z
      (fun τ : ℍ ↦ (η τ)⁻¹) (-1 / 2) (1 / 24)
      (fun n ↦ (Fintype.card n.Partition : ℝ)) where
  mdiff := Derivative.inv_eta_mdifferentiable
  pole_pos := by norm_num
  lead_ne_zero := by simp
  norm_smul γ τ := by
    rw [Derivative.inv_eta_SL_smul γ τ, norm_mul, norm_mul]
    have hν24 : ‖Derivative.etaInvMultiplier γ‖ ^ 24 = 1 := by
      rw [← norm_pow, Derivative.etaInvMultiplier_pow_24, norm_one]
    have hν1 : ‖Derivative.etaInvMultiplier γ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 24 ≠ 0)).mp hν24
    have hden_pos : 0 < ‖UpperHalfPlane.denom γ τ‖ :=
      norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ τ)
    have hsq1 : ‖Derivative.etaHalfWeightFactor γ τ‖ ^ 2 = (‖UpperHalfPlane.denom γ τ‖)⁻¹ := by
      rw [← norm_pow, Derivative.etaHalfWeightFactor_sq, norm_inv]
    have hsq2 : (‖UpperHalfPlane.denom γ τ‖ ^ (-1 / 2 : ℝ)) ^ 2 =
        (‖UpperHalfPlane.denom γ τ‖)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le,
        show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hs_norm : ‖Derivative.etaHalfWeightFactor γ τ‖ =
        ‖UpperHalfPlane.denom γ τ‖ ^ (-1 / 2 : ℝ) := by
      have hdiff : (‖Derivative.etaHalfWeightFactor γ τ‖ -
          ‖UpperHalfPlane.denom γ τ‖ ^ (-1 / 2 : ℝ)) *
          (‖Derivative.etaHalfWeightFactor γ τ‖ +
            ‖UpperHalfPlane.denom γ τ‖ ^ (-1 / 2 : ℝ)) = 0 := by
        nlinarith [hsq1, hsq2]
      rcases mul_eq_zero.mp hdiff with h | h
      · linarith
      · have hnn1 : 0 ≤ ‖Derivative.etaHalfWeightFactor γ τ‖ := norm_nonneg _
        have hnn2 : 0 < ‖UpperHalfPlane.denom γ τ‖ ^ (-1 / 2 : ℝ) :=
          Real.rpow_pos_of_pos hden_pos _
        linarith
    rw [hν1, one_mul, hs_norm]
  exists_S_mul := ⟨1, norm_one, fun τ ↦ by simpa using inv_eta_smul_S τ⟩
  hasSum_fourier τ := by
    let q : ℂ := Function.Periodic.qParam 1 (τ : ℂ)
    have hq_lt : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hpart := Combinatorics.hasSum_complex_weightedPartitionCount_mul_pow_tprod
      Combinatorics.hasPolyWeightGrowth_const_one hq_lt
    have hmult : Multipliable fun k : ℕ ↦ 1 - q ^ (k + 1) := multipliable_one_sub_pow hq_lt
    have hprod_ne : (∏' k : ℕ, (1 - q ^ (k + 1))) ≠ 0 := by
      simpa [eta_q, q] using eta_tprod_ne_zero τ.2
    have htprod_eq : (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ 1)⁻¹) =
        (∏' k : ℕ, (1 - eta_q k (τ : ℂ)))⁻¹ := by
      simp only [pow_one]
      rw [← hmult.tprod_inv₀ hprod_ne]
    rw [htprod_eq] at hpart
    have hmul := hpart.mul_right (Function.Periodic.qParam 24 (τ : ℂ))⁻¹
    have hval : (∏' k : ℕ, (1 - eta_q k (τ : ℂ)))⁻¹ *
        (Function.Periodic.qParam 24 (τ : ℂ))⁻¹ = (η τ)⁻¹ := by
      rw [eta, mul_inv_rev]
    rw [hval] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    rw [Combinatorics.weightedPartitionCount_const_one, Complex.ofReal_natCast,
      mul_assoc (Fintype.card n.Partition : ℂ)]
    congr 1
    dsimp [q]
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- The real $S$-multiplier sign of $\eta(\tau)^{-1}$ equals $+1$. -/
theorem sMultiplierSign_inv_eta :
    isWeaklyHolomorphicSL2Z_inv_eta.sMultiplierSign = 1 := by
  have h1 := isWeaklyHolomorphicSL2Z_inv_eta.smul_S_eq_sMultiplierSign UpperHalfPlane.I
  have h2 := inv_eta_smul_S UpperHalfPlane.I
  rw [h2] at h1
  have hcpow : (-Complex.I * (UpperHalfPlane.I : ℂ)) ^ ((-1 / 2 : ℝ) : ℂ) = 1 := by
    rw [UpperHalfPlane.coe_I, show -Complex.I * Complex.I = (1 : ℂ) by simp, Complex.one_cpow]
  rw [hcpow, one_mul, mul_one] at h1
  have hη_ne : (η (UpperHalfPlane.I : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (eta_ne_zero UpperHalfPlane.I.2)
  have hc : (isWeaklyHolomorphicSL2Z_inv_eta.sMultiplierSign : ℂ) = 1 :=
    mul_right_cancel₀ hη_ne (by simpa [one_mul] using h1.symm)
  exact_mod_cast hc

end ModularForm

/-! ### 2. Hardy--Ramanujan Partition Asymptotic and Partition Jensen Hyperbolicity -/

/-- **Hardy--Ramanujan Partition Asymptotic Formula**:
$$\lim_{n \to \infty} \frac{\mathrm{card}(\mathrm{Partition}\,n)}
  {\frac{1}{4 n \sqrt{3}} \exp\!\left(\pi \sqrt{2 n / 3}\right)} = 1.$$ -/
theorem tendsto_card_partition_div_hardyRamanujan :
    Tendsto
      (fun n : ℕ ↦
        (Fintype.card n.Partition : ℝ) /
          ((1 / (4 * (n : ℝ) * Real.sqrt 3)) *
            Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))))
      atTop (𝓝 1) := by
  have hsaddle := ModularForm.isWeaklyHolomorphicSL2Z_inv_eta.tendsto_div_modularSaddlePrefactor
  rw [ModularForm.sMultiplierSign_inv_eta, Fintype.card_unique, Nat.cast_one] at hsaddle
  have hconst_m : ((1 / 24 : ℝ) ^ ((1 - 2 * (-1 / 2 : ℝ)) / 4) / Real.sqrt 2) =
      1 / (4 * Real.sqrt 3) := by
    rw [show (1 - 2 * (-1 / 2 : ℝ)) / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_div zero_le_one, Real.sqrt_one, div_div, ← Real.sqrt_mul (by norm_num)]
    have h48 : Real.sqrt (24 * 2) = 4 * Real.sqrt 3 := by
      rw [show (24 * 2 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [h48]
  -- Show the ratio between `modularSaddlePrefactor` and the Hardy-Ramanujan term tends to 1.
  have hrat_u : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1 / 24)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 24 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub := (tendsto_const_nhds (x := (1 : ℝ)).sub h0).inv₀ (by norm_num)
    rw [sub_zero, inv_one] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hexp_diff : Tendsto (fun n : ℕ ↦
      4 * Real.pi * Real.sqrt ((1 / 24 : ℝ) * ((n : ℝ) - 1 / 24)) -
        Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun n : ℕ ↦
        -(Real.pi / (12 * Real.sqrt 6)) /
          (Real.sqrt ((n : ℝ) - 1 / 24) + Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) - 1 / 24) + Real.sqrt (n : ℝ))
          atTop atTop :=
        tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _))
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop hden
    refine hsq_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hu0 : 0 < (n : ℝ) - 1 / 24 := by linarith
    have hn0 : 0 < (n : ℝ) := by linarith
    have h1 : 4 * Real.pi * Real.sqrt ((1 / 24 : ℝ) * ((n : ℝ) - 1 / 24)) =
        (2 * Real.pi / Real.sqrt 6) * Real.sqrt ((n : ℝ) - 1 / 24) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one,
        show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq two_pos.le]
      ring
    have h2 : Real.pi * Real.sqrt (2 * (n : ℝ) / 3) =
        (2 * Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) := by
      rw [show 2 * (n : ℝ) / 3 = (4 / 6 : ℝ) * (n : ℝ) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
      ring
    rw [h1, h2]
    have hsq_u : Real.sqrt ((n : ℝ) - 1 / 24) ^ 2 = (n : ℝ) - 1 / 24 := Real.sq_sqrt hu0.le
    have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
    have hs_sum : Real.sqrt ((n : ℝ) - 1 / 24) + Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    generalize hsu_v : Real.sqrt ((n : ℝ) - 1 / 24) = su at hsq_u hs_sum ⊢
    generalize hsn_v : Real.sqrt (n : ℝ) = sn at hsq_n hs_sum ⊢
    field_simp [hs_sum, hs6]
    nlinarith
  have hexp_rat : Tendsto (fun n : ℕ ↦
      Real.exp (4 * Real.pi * Real.sqrt ((1 / 24 : ℝ) * ((n : ℝ) - 1 / 24)) -
        Real.pi * Real.sqrt (2 * (n : ℝ) / 3))) atTop (𝓝 1) := by
    have hc := (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp hexp_diff
    rw [Real.exp_zero] at hc
    exact hc.congr fun _ ↦ rfl
  have hprod := (hsaddle.mul hrat_u).mul hexp_rat
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu0 : 0 < (n : ℝ) - 1 / 24 := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [UpperHalfPlane.modularSaddlePrefactor_def, one_mul, one_mul, hconst_m,
    show (2 * (-1 / 2 : ℝ) - 3) / 4 = -1 by norm_num, Real.rpow_neg_one, Real.exp_sub]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have he1 : Real.exp (4 * Real.pi * Real.sqrt ((1 / 24 : ℝ) * ((n : ℝ) - 1 / 24))) ≠ 0 :=
    (Real.exp_pos _).ne'
  have he2 : Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hu0.ne', hn0.ne', hs3, he1, he2]
  exact div_self (by linarith)

/-- **Eventual Hyperbolicity of Partition Jensen Polynomials**:
for every integer $d \ge 1$, the Jensen polynomials $J_p^{d, n}(X)$ attached to the integer
partition function $p(n) = \mathrm{card}(\mathrm{Partition}\,n)$ are hyperbolic for all sufficiently
large $n$. -/
theorem eventually_isHyperbolic_jensenPoly_partition {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      (Polynomial.jensenPoly (fun r ↦ (Fintype.card r.Partition : ℝ)) d n).IsHyperbolic :=
  ModularForm.isWeaklyHolomorphicSL2Z_inv_eta.eventually_isHyperbolic_jensenPoly hd

/-- Explicit two-term logarithmic shift sequence for the partition function $p(n)$:
$$A_p(n) := \frac{2\pi}{\sqrt{24 n - 1}} - \frac{24}{24 n - 1}.$$ -/
noncomputable def partitionShiftA (n : ℕ) : ℝ :=
  2 * Real.pi / Real.sqrt (24 * (n : ℝ) - 1) - 24 / (24 * (n : ℝ) - 1)

/-- Definitional unfolding of `partitionShiftA`. -/
theorem partitionShiftA_def (n : ℕ) :
    partitionShiftA n =
      2 * Real.pi / Real.sqrt (24 * (n : ℝ) - 1) - 24 / (24 * (n : ℝ) - 1) := by
  rw [partitionShiftA]

/-- Explicit two-term Gaussian scale sequence for the partition function $p(n)$:
$$\delta_p(n) := \sqrt{\frac{12\pi}{(24 n - 1)^{3/2}} - \frac{288}{(24 n - 1)^2}}.$$ -/
noncomputable def partitionDelta (n : ℕ) : ℝ :=
  Real.sqrt (12 * Real.pi / (24 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) -
    288 / (24 * (n : ℝ) - 1) ^ 2)

/-- Definitional unfolding of `partitionDelta`. -/
theorem partitionDelta_def (n : ℕ) :
    partitionDelta n =
      Real.sqrt (12 * Real.pi / (24 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) -
        288 / (24 * (n : ℝ) - 1) ^ 2) := by
  rw [partitionDelta]

/-- For every $n \ge 1$, `partitionShiftA n` coincides identically with
`UpperHalfPlane.modularShiftA (-1 / 2) (1 / 24) n`. -/
theorem partitionShiftA_eq_modularShiftA {n : ℕ} (hn : 1 ≤ n) :
    partitionShiftA n = UpperHalfPlane.modularShiftA (-1 / 2) (1 / 24) n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h24 : 0 < 24 * (n : ℝ) - 1 := by linarith
  rw [partitionShiftA_def, UpperHalfPlane.modularShiftA_def,
    show (n : ℝ) - 1 / 24 = (24 * (n : ℝ) - 1) / 24 by ring,
    Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div h24.le]
  have hs24 : Real.sqrt 24 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_n : Real.sqrt (24 * (n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr h24).ne'
  field_simp [hs24, hs_n, h24.ne']
  ring

/-- For every $n \ge 1$, `partitionDelta n` coincides identically with
`UpperHalfPlane.modularDelta (-1 / 2) (1 / 24) n`. -/
theorem partitionDelta_eq_modularDelta {n : ℕ} (hn : 1 ≤ n) :
    partitionDelta n = UpperHalfPlane.modularDelta (-1 / 2) (1 / 24) n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h24 : 0 < 24 * (n : ℝ) - 1 := by linarith
  rw [partitionDelta_def, UpperHalfPlane.modularDelta_def]
  congr 1
  rw [show (n : ℝ) - 1 / 24 = (24 * (n : ℝ) - 1) / 24 by ring,
    Real.div_rpow h24.le (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h24_32 : (24 : ℝ) ^ (3 / 2 : ℝ) = 24 * Real.sqrt 24 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h24_32, div_pow]
  have hs24 : Real.sqrt 24 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hp32 : (24 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h24 _).ne'
  have hp2 : (24 * (n : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 h24.ne'
  field_simp [hs24, hp32, hp2]
  ring

/-- Coefficientwise convergence $\widehat{J}_p^{d, n}(X) \to H_d(X)$ for the integer partition
function under `(exp ∘ partitionShiftA, partitionDelta)`. -/
theorem tendsto_coeff_renormalizedJensenPoly_partition {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (Polynomial.renormalizedJensenPoly (fun r ↦ (Fintype.card r.Partition : ℝ))
          (fun r ↦ Real.exp (partitionShiftA r)) partitionDelta d n).coeff j)
      atTop (𝓝 ((Polynomial.jensenHermite d).coeff j)) := by
  have hmod := ModularForm.isWeaklyHolomorphicSL2Z_inv_eta.tendsto_coeff_renormalizedJensenPoly hd j
  refine hmod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Polynomial.renormalizedJensenPoly_def, partitionShiftA_eq_modularShiftA hn,
    partitionDelta_eq_modularDelta hn]

/-- Locally uniform convergence $\widehat{J}_p^{d, n}(X) \to H_d(X)$ on compact subsets of
$\mathbb{R}$ for the integer partition function under `(exp ∘ partitionShiftA, partitionDelta)`. -/
theorem tendstoUniformlyOn_renormalizedJensenPoly_partition {d : ℕ} (hd : 1 ≤ d)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (x : ℝ) ↦
        (Polynomial.renormalizedJensenPoly (fun r ↦ (Fintype.card r.Partition : ℝ))
          (fun r ↦ Real.exp (partitionShiftA r)) partitionDelta d n).eval x)
      (fun x : ℝ ↦ (Polynomial.jensenHermite d).eval x) atTop K :=
  Polynomial.tendstoUniformlyOn_eval_of_tendsto_coeff_real
    (fun n ↦ Polynomial.natDegree_renormalizedJensenPoly_le _ _ _ d n)
    (Polynomial.natDegree_jensenHermite d).le
    (fun j _ ↦ tendsto_coeff_renormalizedJensenPoly_partition hd j) hK

/-! ### 4. Weight-$(-2)$ Modular Form $E_4 E_6 / \Delta$ ($s_S = -1$) -/

namespace ModularForm

/-- The weight-$(-2)$ weakly holomorphic modular form $E_4(\tau) E_6(\tau) / \Delta(\tau)$ satisfies
`IsWeaklyHolomorphicSL2Z` with $k = -2$, $m = 1$, and shifted Laurent coefficients
`n ↦ (e4MulE6DivDeltaCoeff ((n : ℤ) - 1) : ℝ)`. -/
theorem isWeaklyHolomorphicSL2Z_e4MulE6DivDiscriminant :
    UpperHalfPlane.IsWeaklyHolomorphicSL2Z
      e4MulE6DivDiscriminant (-2) 1
      (fun n ↦ (e4MulE6DivDeltaCoeff ((n : ℤ) - 1) : ℝ)) where
  mdiff := mdifferentiable_e4MulE6DivDiscriminant
  pole_pos := one_pos
  lead_ne_zero := by simp
  norm_smul γ τ := by
    have hsl := congrFun (e4MulE6DivDiscriminant_slash γ) τ
    have h1 : e4MulE6DivDiscriminant (γ • τ) * UpperHalfPlane.denom γ τ ^ (2 : ℤ) =
        e4MulE6DivDiscriminant τ := by
      simpa only [ModularForm.SL_slash_apply, neg_neg] using hsl
    have hnorm := congr_arg Norm.norm h1
    rw [norm_mul, norm_zpow, zpow_ofNat] at hnorm
    have hden : 0 < ‖UpperHalfPlane.denom γ τ‖ :=
      norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ τ)
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hden.le, Real.rpow_natCast]
    field_simp [hden.ne'] at hnorm ⊢
    linarith
  exists_S_mul := by
    refine ⟨-1, by simp, fun τ ↦ ?_⟩
    have hsl := congrFun (e4MulE6DivDiscriminant_slash ModularGroup.S) τ
    have h1 : e4MulE6DivDiscriminant (ModularGroup.S • τ) * (τ : ℂ) ^ (2 : ℤ) =
        e4MulE6DivDiscriminant τ := by
      simpa only [ModularForm.SL_slash_apply, neg_neg, ModularGroup.denom_S] using hsl
    have hcpow : (-1 : ℂ) * (-Complex.I * (τ : ℂ)) ^ ((-2 : ℝ) : ℂ) = ((τ : ℂ) ^ (2 : ℕ))⁻¹ := by
      rw [show ((-2 : ℝ) : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
        zpow_neg, zpow_ofNat, mul_pow,
        show (-Complex.I) ^ 2 = (-1 : ℂ) by rw [neg_sq, Complex.I_sq]]
      have hτ2 : (τ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 τ.ne_zero
      field_simp [hτ2]
    rw [hcpow]
    rw [zpow_ofNat] at h1
    have hτ2 : (τ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 τ.ne_zero
    rw [← h1, mul_left_comm, inv_mul_cancel₀ hτ2, mul_one]
  hasSum_fourier τ := by
    have hs := hasSum_e4MulE6DivDiscriminant τ
    refine hs.congr_fun fun n ↦ ?_
    rw [Complex.ofReal_intCast]
    congr 1
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [← Complex.exp_int_mul]
    congr 1; push_cast; ring

/-- Eventual hyperbolicity of the Jensen polynomials attached to the Fourier coefficients of
$E_4(\tau) E_6(\tau) / \Delta(\tau)$ (whose $S$-multiplier sign is $s_S = -1$, so its coefficients
are eventually strictly negative). -/
theorem eventually_isHyperbolic_jensenPoly_e4MulE6DivDeltaCoeff {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      (Polynomial.jensenPoly
        (fun r ↦ (e4MulE6DivDeltaCoeff ((r : ℤ) - 1) : ℝ)) d n).IsHyperbolic :=
  isWeaklyHolomorphicSL2Z_e4MulE6DivDiscriminant.eventually_isHyperbolic_jensenPoly hd

end ModularForm

end
