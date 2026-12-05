module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenCore
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveModel
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.FieldTheory.RatFunc.Transcendental
public import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ModularFunctionField
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Kodaira–Spencer Regular Differentials of Weight-Two Cusp Forms on $X_1(M)$

This module constructs the canonical embedding of complex weight-two cusp forms on $\Gamma_1(M)$
($M \ge 5$) into the space of everywhere-regular Weil differentials on the modular function field
$\mathcal{M}(X_1(M)) / \mathbb{C}$, under standard Lean axioms:

1. **Ramanujan–Serre derivatives of $\Delta$ and $j$**: from Mathlib's Ramanujan formulas for
   $E_4$ and $E_6$, we derive $D\Delta = E_2 \Delta$ and $Dj = -E_4^2 E_6 / \Delta$, together with
   the formal differentiation law $q\text{-exp}(Df) = q \cdot (q\text{-exp}(f))'$ and its Laurent
   form $q \cdot (q\text{-exp}(j))' = -E_4^2 E_6 / \Delta$.
2. **Meromorphic quotient descent (`cuspFormQuotientJ`)**: for any $F \in S_2(\Gamma_1(M))$, the
   ratio $g_F = F / Dj = -(F \cdot \Delta) / (E_4^2 E_6)$ of weight-$14$ modular forms descends to
   a meromorphic function $g_F \in \mathcal{M}(X_1(M))$, giving a $\mathbb{C}$-linear injection
   $S_2(\Gamma_1(M)) \hookrightarrow \mathcal{M}(X_1(M))$ whose $q$-expansion at $\infty$ has
   coefficients in any subfield $K \subseteq \mathbb{C}$ containing the Fourier coefficients of $F$.
3. **Formal $q$-expansion identity at $\infty$ (`qExpansion_cuspFormToRegularDiff`)**:
   $(q\text{-exp}(g_F)) \cdot (q\text{-exp}(j))' = q^{-1} q\text{-exp}(F)$, identifying the
   $q^n$ coefficient of $g_F \, dj/dq$ with $a_{n+1}(F)$ (`coeff_qExpansion_cuspFormToRegularDiff`).

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005),
  Ch. 2 and Ch. 3.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Ch. 2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Ch. 1 and Ch. 4.
-/

public section

noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.ProjectiveSpecialLinearGroup
  Matrix.SpecialLinearGroup MulAction Subgroup Subgroup.CompactifiedQuotient
  TauCeti TauCeti.ModularGroup TauCeti.UpperHalfPlane UpperHalfPlane
open OnePoint hiding map_smul
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open scoped IntermediateField LaurentSeries Manifold MatrixGroups ModularForm Topology

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential

/-! ### 1. Ramanujan–Serre Derivatives of $\Delta$ and $j$, and Formal $q$-Differentiation -/

private lemma hasDerivAt_normalizedDeriv {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    HasDerivAt (f ∘ ofComplex)
      (2 * Real.pi * Complex.I * Derivative.normalizedDerivOfComplex f z) (z : ℂ) := by
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h : 2 * (Real.pi : ℂ) * Complex.I * Derivative.normalizedDerivOfComplex f z =
      deriv (f ∘ ofComplex) (z : ℂ) := by
    rw [Derivative.normalizedDerivOfComplex, mul_inv_cancel_left₀ hne]
  rw [h]
  exact (UpperHalfPlane.analyticAt_comp_ofComplex hf z.im_pos).differentiableAt.hasDerivAt

/-- **Ramanujan's derivative formula for the modular discriminant**:
`D Δ = E₂ · Δ`, where `D = (2 π i)⁻¹ d/dz`. -/
theorem normalizedDerivOfComplex_discriminant :
    Derivative.normalizedDerivOfComplex ModularForm.discriminant =
      EisensteinSeries.E2 * ModularForm.discriminant := by
  funext z
  have hE4 := hasDerivAt_normalizedDeriv (ModularFormClass.holo ModularForm.E₄) z
  have hE6 := hasDerivAt_normalizedDeriv (ModularFormClass.holo ModularForm.E₆) z
  have hcomb : HasDerivAt
      (fun w : ℂ ↦
        ((ModularForm.E₄ (ofComplex w)) ^ 3 - (ModularForm.E₆ (ofComplex w)) ^ 2) / 1728)
      ((3 * ModularForm.E₄ z ^ 2 *
          (2 * Real.pi * Complex.I * Derivative.normalizedDerivOfComplex ModularForm.E₄ z) -
        2 * ModularForm.E₆ z ^ 1 *
          (2 * Real.pi * Complex.I * Derivative.normalizedDerivOfComplex ModularForm.E₆ z)) /
        1728) (z : ℂ) := by
    simpa [Function.comp_apply, ofComplex_apply] using ((hE4.pow 3).sub (hE6.pow 2)).div_const 1728
  have heq : (ModularForm.discriminant ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ ↦
        ((ModularForm.E₄ (ofComplex w)) ^ 3 - (ModularForm.E₆ (ofComplex w)) ^ 2) / 1728 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq ⟨w, hw⟩
  have hderiv : deriv (ModularForm.discriminant ∘ ofComplex) (z : ℂ) =
      (3 * ModularForm.E₄ z ^ 2 *
          (2 * Real.pi * Complex.I * Derivative.normalizedDerivOfComplex ModularForm.E₄ z) -
        2 * ModularForm.E₆ z *
          (2 * Real.pi * Complex.I * Derivative.normalizedDerivOfComplex ModularForm.E₆ z)) /
        1728 := by
    simpa [pow_one] using (hcomb.congr_of_eventuallyEq heq).deriv
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hD4 := congrFun Derivative.normalizedDerivOfComplex_E₄ z
  have hD6 := congrFun Derivative.normalizedDerivOfComplex_E₆ z
  have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at hD4 hD6
  rw [Derivative.normalizedDerivOfComplex, hderiv, Pi.mul_apply, hD4, hD6, hΔ]
  field_simp [hne]; ring

/-- **Ramanujan–Serre derivative of the modular invariant `j`**:
`D j = -E₄² E₆ / Δ`, where `D = (2 π i)⁻¹ d/dz`. -/
theorem normalizedDerivOfComplex_j (z : ℍ) :
    Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j z =
      -(ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) / ModularForm.discriminant z := by
  have hE4 := hasDerivAt_normalizedDeriv (ModularFormClass.holo ModularForm.E₄) z
  have hΔ : HasDerivAt (ModularForm.discriminant ∘ ofComplex)
      (2 * Real.pi * Complex.I *
        Derivative.normalizedDerivOfComplex ModularForm.discriminant z) (z : ℂ) := by
    rw [← CuspForm.coe_discriminant]
    exact hasDerivAt_normalizedDeriv (ModularFormClass.holo CuspForm.discriminant) z
  have hΔ0 : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hdiv := (hE4.pow 3).div hΔ (by simpa [Function.comp_apply, ofComplex_apply] using hΔ0)
  have heq : (TauCeti.ModularForm.j ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      ((⇑ModularForm.E₄ ∘ ofComplex) ^ 3 / (ModularForm.discriminant ∘ ofComplex)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply, Pi.div_apply, Pi.pow_apply, ofComplex_apply_of_im_pos hw,
      TauCeti.ModularForm.j_apply]
  have hderiv := (hdiv.congr_of_eventuallyEq heq).deriv
  simp only [Function.comp_apply, Pi.pow_apply, ofComplex_apply] at hderiv
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hD4 := congrFun Derivative.normalizedDerivOfComplex_E₄ z
  have hDΔ := congrFun normalizedDerivOfComplex_discriminant z
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at hD4 hDΔ
  rw [Derivative.normalizedDerivOfComplex, hderiv, hD4, hDΔ]
  field_simp [hne, hΔ0]; ring

private lemma hasDerivAt_qParam_one (w : ℂ) :
    HasDerivAt (Function.Periodic.qParam (1 : ℝ))
      (2 * Real.pi * Complex.I * Function.Periodic.qParam (1 : ℝ) w) w := by
  have hlin : HasDerivAt (fun u : ℂ ↦ 2 * Real.pi * Complex.I * u / ((1 : ℝ) : ℂ))
      (2 * Real.pi * Complex.I) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  have hcexp := hlin.cexp
  have hfn : (fun u : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * u / ((1 : ℝ) : ℂ))) =
      Function.Periodic.qParam (1 : ℝ) := by
    funext u; simp [Function.Periodic.qParam]
  rw [hfn] at hcexp
  simpa [Function.Periodic.qParam, mul_comm] using hcexp

private lemma iteratedDeriv_id_mul_deriv (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (n : ℕ) :
    iteratedDeriv n (fun q : ℂ ↦ q * deriv F q) 0 = n * iteratedDeriv n F 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have h := iteratedDeriv_mul (n := m + 1)
      (contDiffAt_id (𝕜 := ℂ) (x := (0 : ℂ)) |>.of_le le_top)
      (hF.deriv.contDiffAt.of_le le_top)
    change iteratedDeriv (m + 1) (id * deriv F) 0 = _
    rw [h, Finset.sum_range_succ']
    have hrest : ∀ k ∈ Finset.range (m + 1),
        ((m + 1).choose (k + 1) : ℂ) * iteratedDeriv (k + 1) id 0 *
          iteratedDeriv (m + 1 - (k + 1)) (deriv F) 0 =
        if k = 0 then (m + 1 : ℂ) * iteratedDeriv m (deriv F) 0 else 0 := by
      intro k _
      cases k with
      | zero => simp [iteratedDeriv_one]
      | succ k' =>
        have hzero : iteratedDeriv (k' + 2) (id : ℂ → ℂ) 0 = 0 := by
          rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ (1 : ℂ) from by ext; simp,
            iteratedDeriv_succ', deriv_const']
          simp
        simp [hzero]
    rw [Finset.sum_congr rfl hrest, Finset.sum_ite_eq' (Finset.range (m + 1)) 0]
    simp only [Finset.mem_range, Nat.succ_pos', ↓reduceIte, Nat.choose_zero_right, Nat.cast_one,
      iteratedDeriv_zero, id_eq, mul_zero, zero_mul, add_zero, ← iteratedDeriv_succ', Nat.cast_add]

private lemma cuspFunction_normalizedDeriv_eventuallyEq {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) 1) (han : AnalyticAt ℂ (cuspFunction 1 f) 0) :
    cuspFunction 1 (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝[≠] 0]
      fun q : ℂ ↦ q * deriv (cuspFunction 1 f) q := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (han.eventually_analyticAt.and (Metric.ball_mem_nhds (0 : ℂ) one_pos))] with
      q hq0 ⟨hqan, hqball⟩
  let τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos (mem_ball_zero_iff.mp hqball) hq0⟩
  have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q :=
    Function.Periodic.qParam_right_inv one_ne_zero hq0
  have hcusp_at : cuspFunction 1 (Derivative.normalizedDerivOfComplex f) q =
      Derivative.normalizedDerivOfComplex f τ := by
    rw [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
    simp [τ, ofComplex_apply_of_im_pos τ.im_pos]
  have hcomp_ev : (f ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      (cuspFunction 1 f) ∘ Function.Periodic.qParam (1 : ℝ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simpa [Function.comp_apply, ofComplex_apply_of_im_pos hw] using
      (UpperHalfPlane.eq_cuspFunction ⟨w, hw⟩ one_ne_zero hper).symm
  have hcomp_deriv : HasDerivAt ((cuspFunction 1 f) ∘ Function.Periodic.qParam (1 : ℝ))
      (deriv (cuspFunction 1 f) q * (2 * Real.pi * Complex.I * q)) (τ : ℂ) := by
    have h1 : HasDerivAt (cuspFunction 1 f) (deriv (cuspFunction 1 f) q)
        (Function.Periodic.qParam (1 : ℝ) (τ : ℂ)) := by
      rw [hqτ]; exact hqan.differentiableAt.hasDerivAt
    have h2 := hasDerivAt_qParam_one (τ : ℂ); rw [hqτ] at h2
    exact h1.comp (τ : ℂ) h2
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hcusp_at, Derivative.normalizedDerivOfComplex,
    (hcomp_deriv.congr_of_eventuallyEq hcomp_ev).deriv]
  field_simp [hne]

/-- **Formal $q$-expansion differentiation**: for any $1$-periodic holomorphic function $f$ on
$\mathbb{H}$ whose width-$1$ cusp function is analytic at $0$, the normalized derivative
$Df = (2\pi i)^{-1} f'$ has $q$-expansion $q \cdot \frac{d}{dq}(q\text{-exp}(f))$. -/
theorem qExpansion_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) 1) (han : AnalyticAt ℂ (cuspFunction 1 f) 0) :
    qExpansion 1 (Derivative.normalizedDerivOfComplex f) =
      PowerSeries.X * PowerSeries.derivative (qExpansion 1 f) := by
  have hprod_an : AnalyticAt ℂ (fun q : ℂ ↦ q * deriv (cuspFunction 1 f) q) 0 :=
    analyticAt_id.mul han.deriv
  have hEq : cuspFunction 1 (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝 0]
      fun q : ℂ ↦ q * deriv (cuspFunction 1 f) q :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
      (cuspFunction_normalizedDeriv_eventuallyEq hper han) hprod_an.continuousAt
  ext n
  rw [UpperHalfPlane.qExpansion_coeff, hEq.iteratedDeriv_eq n, iteratedDeriv_id_mul_deriv _ han n]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, UpperHalfPlane.qExpansion_coeff]
    push_cast; ring

private lemma coe_powerSeries_X_laurent :
    ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
  ext n; cases n with
  | ofNat k => cases k with | zero => simp | succ k' => cases k' <;> simp
  | negSucc k => simp

private lemma laurentDerivative_ofPowerSeries (p : PowerSeries ℂ) :
    LaurentSeries.derivative ℂ (p : LaurentSeries ℂ) =
      ((PowerSeries.derivative p : PowerSeries ℂ) : LaurentSeries ℂ) := by
  ext n; cases n with
  | ofNat k => simp [LaurentSeries.derivative_apply]
  | negSucc k => cases k <;> simp [LaurentSeries.derivative_apply]

private lemma qExpansion_neg_of_analyticAt {f : ℍ → ℂ} (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) :
    qExpansion 1 (-f) = -qExpansion 1 f := by
  have h0 : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := by
    have hfun : (0 : ℍ → ℂ) = fun _ ↦ (0 : ℂ) := rfl
    rw [hfun, UpperHalfPlane.cuspFunction_const]; exact analyticAt_const
  have hsub := UpperHalfPlane.qExpansion_sub h0 hf
  rwa [zero_sub, UpperHalfPlane.qExpansion_zero, zero_sub] at hsub

private lemma laurentQExpansion_discriminant_ne_zero :
    (qExpansion 1 ModularForm.discriminant : LaurentSeries ℂ) ≠ 0 := by
  intro h0
  have hc1 := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff 1) h0
  have h1 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (qExpansion 1 ModularForm.discriminant) 1
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at h1
  rw [h1, ModularForm.discriminant_qExpansion_coeff_one] at hc1
  exact one_ne_zero hc1

private lemma laurentQExpansion_E4_ne_zero :
    (qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff 0) h0
  have h0' := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (qExpansion 1 ModularForm.E₄) 0
  rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h0'
  rw [h0', EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at hc
  exact one_ne_zero hc

private lemma laurentQExpansion_E6_ne_zero :
    (qExpansion 1 ModularForm.E₆ : LaurentSeries ℂ) ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff 0) h0
  have h0' := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (qExpansion 1 ModularForm.E₆) 0
  rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h0'
  rw [h0', EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩] at hc
  exact one_ne_zero hc

/-- **Laurent derivative of the $j$-invariant**:
$q \cdot (q\text{-exp}(j))' = -E_4^2 E_6 / \Delta$ in
$\mathbb{C}\llparenthesis q \rrparenthesis$. -/
theorem laurentQExpansion_deriv_j :
    HahnSeries.single (1 : ℤ) (1 : ℂ) *
        LaurentSeries.derivative ℂ
          (TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j) =
      -((qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ^ 2 *
          (qExpansion 1 ModularForm.E₆ : LaurentSeries ℂ)) /
        (qExpansion 1 ModularForm.discriminant : LaurentSeries ℂ) := by
  let g : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ
  have hDg_fun : Derivative.normalizedDerivOfComplex g =
      fun τ : ℍ ↦ g τ + Function.Periodic.qParam 1 τ *
        Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j τ := by
    funext z
    have hprod := (hasDerivAt_qParam_one (z : ℂ)).mul
      (hasDerivAt_normalizedDeriv TauCeti.ModularForm.j_mdifferentiable z)
    have heq : (g ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
        fun w : ℂ ↦ Function.Periodic.qParam 1 w * TauCeti.ModularForm.j (ofComplex w) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
      simp [g, Function.comp_apply, ofComplex_apply_of_im_pos hw]
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [Derivative.normalizedDerivOfComplex, (hprod.congr_of_eventuallyEq heq).deriv]
    simp only [g, Function.comp_apply, ofComplex_apply]
    field_simp [hne]
  have hqExp_Dg : qExpansion 1 (Derivative.normalizedDerivOfComplex g) =
      PowerSeries.X * PowerSeries.derivative (qExpansion 1 g) :=
    qExpansion_normalizedDerivOfComplex TauCeti.ModularForm.periodic_qParam_mul_j_comp_ofComplex
      TauCeti.ModularForm.analyticAt_cuspFunction_qParam_mul_j
  have h_an_Dg : AnalyticAt ℂ (cuspFunction 1 (Derivative.normalizedDerivOfComplex g)) 0 := by
    have hprod_an := analyticAt_id.mul
      TauCeti.ModularForm.analyticAt_cuspFunction_qParam_mul_j.deriv
    exact hprod_an.congr
      (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
        (cuspFunction_normalizedDeriv_eventuallyEq
          TauCeti.ModularForm.periodic_qParam_mul_j_comp_ofComplex
          TauCeti.ModularForm.analyticAt_cuspFunction_qParam_mul_j) hprod_an.continuousAt).symm
  have hDj_eq : (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ *
      Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j τ) =
      Derivative.normalizedDerivOfComplex g - g := by
    funext τ; rw [Pi.sub_apply, hDg_fun]; ring
  have hqDj : (qExpansion 1 (Derivative.normalizedDerivOfComplex g) - qExpansion 1 g :
        PowerSeries ℂ) =
      qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ *
        Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j τ) := by
    rw [hDj_eq]
    exact (UpperHalfPlane.qExpansion_sub h_an_Dg
      TauCeti.ModularForm.analyticAt_cuspFunction_qParam_mul_j).symm
  have h_an_qDj : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ *
      Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j τ)) 0 := by
    rw [hDj_eq]
    have hsub_ev : cuspFunction 1 (Derivative.normalizedDerivOfComplex g - g) =ᶠ[𝓝[≠] 0]
        fun q ↦ cuspFunction 1 (Derivative.normalizedDerivOfComplex g) q - cuspFunction 1 g q := by
      filter_upwards [self_mem_nhdsWithin] with q hq0
      simp only [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
        Function.comp_apply, Pi.sub_apply]
    have hsub_an := h_an_Dg.sub TauCeti.ModularForm.analyticAt_cuspFunction_qParam_mul_j
    exact hsub_an.congr
      (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hsub_ev
        hsub_an.continuousAt).symm
  have hLHS : HahnSeries.single (1 : ℤ) (1 : ℂ) *
      LaurentSeries.derivative ℂ
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j) =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) *
        (qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ *
          Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j τ) : LaurentSeries ℂ) := by
    rw [← hqDj, TauCeti.ModularForm.laurentQExpansion_j, LaurentSeries.derivative_mul, hqExp_Dg]
    have hderiv_single : LaurentSeries.derivative ℂ (HahnSeries.single (-1 : ℤ) (1 : ℂ)) =
        -HahnSeries.single (-2 : ℤ) (1 : ℂ) := by
      ext n
      simp only [LaurentSeries.derivative_apply, HahnSeries.coeff_neg, HahnSeries.coeff_single]
      by_cases hn : n = -2
      · subst hn; norm_num
      · simp [hn]
    rw [hderiv_single, laurentDerivative_ofPowerSeries, map_sub, map_mul, coe_powerSeries_X_laurent]
    calc
      HahnSeries.single 1 (1 : ℂ) *
          (-HahnSeries.single (-2) 1 * (qExpansion 1 g : LaurentSeries ℂ) +
            HahnSeries.single (-1) 1 * (PowerSeries.derivative (qExpansion 1 g) : LaurentSeries ℂ))
        = (-(HahnSeries.single 1 (1 : ℂ) * HahnSeries.single (-2) 1)) *
            (qExpansion 1 g : LaurentSeries ℂ) +
          (HahnSeries.single 1 (1 : ℂ) * HahnSeries.single (-1) 1) *
            (PowerSeries.derivative (qExpansion 1 g) : LaurentSeries ℂ) := by ring
      _ = -HahnSeries.single (-1) (1 : ℂ) * (qExpansion 1 g : LaurentSeries ℂ) +
          HahnSeries.single 0 (1 : ℂ) *
            (PowerSeries.derivative (qExpansion 1 g) : LaurentSeries ℂ) := by
          rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single]
          have h1 : (1 : ℤ) + (-2) = -1 := by norm_num
          have h2 : (1 : ℤ) + (-1) = 0 := by norm_num
          rw [h1, h2, mul_one]
      _ = HahnSeries.single (-1) (1 : ℂ) *
          (HahnSeries.single 1 (1 : ℂ) *
              (PowerSeries.derivative (qExpansion 1 g) : LaurentSeries ℂ) -
            (qExpansion 1 g : LaurentSeries ℂ)) := by
          rw [mul_sub, ← mul_assoc, HahnSeries.single_mul_single]; norm_num; ring
  have hΔ_an := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hE4_an := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL
  have hE6_an := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆ one_pos
    one_mem_strictPeriods_SL
  have hq_an := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1
  rw [hLHS, eq_div_iff laurentQExpansion_discriminant_ne_zero]
  have hmul_ps : qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ *
      Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j τ) *
      qExpansion 1 ModularForm.discriminant =
      -(PowerSeries.X * (qExpansion 1 ModularForm.E₄ ^ 2 * qExpansion 1 ModularForm.E₆)) := by
    have hfun : (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ *
        Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j τ) *
        ⇑CuspForm.discriminant =
        -((fun τ : ℍ ↦ Function.Periodic.qParam 1 τ) *
          (⇑ModularForm.E₄ ^ 2 * ⇑ModularForm.E₆)) := by
      funext τ
      simp only [Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, CuspForm.coe_discriminant,
        normalizedDerivOfComplex_j]
      field_simp [ModularForm.discriminant_ne_zero τ]
    have hE4sq : AnalyticAt ℂ (cuspFunction 1 (⇑ModularForm.E₄ ^ 2)) 0 := by
      rw [TauCeti.UpperHalfPlane.cuspFunction_pow hE4_an.continuousAt 2]; exact hE4_an.pow 2
    have hE46 : AnalyticAt ℂ (cuspFunction 1 (⇑ModularForm.E₄ ^ 2 * ⇑ModularForm.E₆)) 0 := by
      rw [UpperHalfPlane.cuspFunction_mul hE4sq.continuousAt hE6_an.continuousAt]
      exact hE4sq.mul hE6_an
    have hqE46 : AnalyticAt ℂ (cuspFunction 1
        ((fun τ : ℍ ↦ Function.Periodic.qParam 1 τ) *
          (⇑ModularForm.E₄ ^ 2 * ⇑ModularForm.E₆))) 0 := by
      rw [UpperHalfPlane.cuspFunction_mul hq_an.continuousAt hE46.continuousAt]
      exact hq_an.mul hE46
    rw [← CuspForm.coe_discriminant, ← UpperHalfPlane.qExpansion_mul h_an_qDj hΔ_an, hfun,
      qExpansion_neg_of_analyticAt hqE46, UpperHalfPlane.qExpansion_mul hq_an hE46,
      UpperHalfPlane.qExpansion_mul hE4sq hE6_an, TauCeti.UpperHalfPlane.qExpansion_qParam one_pos,
      TauCeti.UpperHalfPlane.qExpansion_pow hE4_an 2]
  have hcast := congrArg (fun p : PowerSeries ℂ ↦ (p : LaurentSeries ℂ)) hmul_ps
  simp only [map_mul, map_neg, map_pow, coe_powerSeries_X_laurent] at hcast
  calc
    HahnSeries.single (-1 : ℤ) (1 : ℂ) *
        (qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ *
          Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j τ) : LaurentSeries ℂ) *
        (qExpansion 1 ModularForm.discriminant : LaurentSeries ℂ)
      = HahnSeries.single (-1 : ℤ) (1 : ℂ) *
          ((qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ *
              Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j τ) : LaurentSeries ℂ) *
            (qExpansion 1 ModularForm.discriminant : LaurentSeries ℂ)) := by ring
    _ = HahnSeries.single (-1 : ℤ) (1 : ℂ) *
          -(HahnSeries.single (1 : ℤ) (1 : ℂ) *
            ((qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ^ 2 *
              (qExpansion 1 ModularForm.E₆ : LaurentSeries ℂ))) := by rw [hcast]
    _ = -((HahnSeries.single (-1 : ℤ) (1 : ℂ) * HahnSeries.single (1 : ℤ) (1 : ℂ)) *
          ((qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ^ 2 *
            (qExpansion 1 ModularForm.E₆ : LaurentSeries ℂ))) := by ring
    _ = -((qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ^ 2 *
          (qExpansion 1 ModularForm.E₆ : LaurentSeries ℂ)) := by
        rw [HahnSeries.single_mul_single]; norm_num

/-! ### 2. Normalized Cusp Datum at $\infty$ and Transcendence of $j$ on $X_1(M)$ -/

/-- Pointwise evaluation of `ratFuncHomX1 M` on `X1 M`. -/
@[simp]
theorem ratFuncHomX1_apply {M : ℕ} [NeZero M] (r : RatFunc ℂ) (x : X1 M) :
    ratFuncHomX1 M r x = RiemannSurface.MeromorphicFunction.ratFuncEquiv r (jGamma1 M x) := by
  have heq : ratFuncHomX1 M =
      (RiemannSurface.MeromorphicFunction.comapₐ (jGamma1 M) (jGamma1 M).holomorphic
        (jGamma1 M).nonconstant).comp RiemannSurface.MeromorphicFunction.ratFuncEquiv.toAlgHom :=
    rfl
  rw [heq, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    RiemannSurface.MeromorphicFunction.comapₐ_apply,
    RiemannSurface.MeromorphicFunction.comap_apply]

private lemma T_mem_Gamma1 (M : ℕ) : _root_.ModularGroup.T ∈ Gamma1 M := by
  rw [Gamma1_mem]; simp [_root_.ModularGroup.T]

lemma one_mem_strictPeriods_Gamma1 (M : ℕ) :
    (1 : ℝ) ∈ ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨_root_.ModularGroup.T, T_mem_Gamma1 M, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [_root_.ModularGroup.T, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Matrix.GeneralLinearGroup.upperRightHom]

/-- The normalized cusp datum at $\infty$ for $\Gamma_1(M)$: identity scaling, width $1$, and
the image of $T$ as primitive positive generator. -/
def cuspDatumInftyX1 (M : ℕ) : ((Gamma1 M).map sl2zToPSL2R).CuspDatum := by
  let γ : ((Gamma1 M).map sl2zToPSL2R) :=
    ⟨sl2zToPSL2R _root_.ModularGroup.T, Subgroup.mem_map_of_mem _ (T_mem_Gamma1 M)⟩
  have hγ : (γ : PSL(2, ℝ)) = Matrix.ProjectiveSpecialLinearGroup.upperRightHom 1 := by
    apply eq_of_smul_eq_smul (α := ℍ); intro z
    calc
      (γ : PSL(2, ℝ)) • z = _root_.ModularGroup.T • z := UpperHalfPlane.sl2zToPSL2R_smul _ z
      _ = Matrix.ProjectiveSpecialLinearGroup.upperRightHom (1 : ℝ) • z := by
        rw [upperRightHom_smul]; apply UpperHalfPlane.ext
        simpa [coe_vadd, add_comm] using (_root_.ModularGroup.coe_T_zpow_smul_eq z (n := 1))
  refine ⟨∞, 1, γ, 1, zero_lt_one, le_antisymm ?_ ?_, by simpa using hγ⟩
  · apply Subgroup.zpowers_le.mpr
    rw [mem_stabilizer_iff, Subgroup.smul_def, hγ]
    exact upperRightHom_smul_infty 1
  · intro g hg
    obtain ⟨a, _, hga⟩ := g.property
    have hfix : Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a) • (∞ : OnePoint ℝ) = ∞ := by
      have h := mem_stabilizer_iff.mp hg
      rwa [Subgroup.smul_def, ← hga, sl2zToPSL2R_apply, OnePoint.pslMk_smul] at h
    have hc : a 1 0 = 0 := by
      rw [OnePoint.smul_infty_eq_self_iff, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at hfix
      simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
        Int.coe_castRingHom] at hfix
      exact_mod_cast hfix
    obtain ⟨n, hn⟩ := _root_.ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
    refine Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext ?_⟩
    apply eq_of_smul_eq_smul (α := ℍ); intro z
    rw [Subgroup.coe_zpow, ← hga, ← map_zpow]
    simp only [UpperHalfPlane.sl2zToPSL2R_smul]
    exact (hn z).symm

@[simp]
theorem cuspDatumInftyX1_cusp (M : ℕ) : (cuspDatumInftyX1 M).cusp = (∞ : OnePoint ℝ) := by rfl

@[simp]
theorem cuspDatumInftyX1_scaling (M : ℕ) : (cuspDatumInftyX1 M).scaling = 1 := by rfl

@[simp]
theorem cuspDatumInftyX1_width (M : ℕ) : (cuspDatumInftyX1 M).width = 1 := by rfl

/-- The Laurent $q$-expansion of `jFuncX1 M` at `cuspDatumInftyX1 M` is the classical
Laurent $q$-expansion of $j$. -/
@[simp]
theorem laurentQExpansion_jFuncX1 (M : ℕ) [NeZero M] :
    Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M) (jFuncX1 M) =
      TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j := by
  rw [Subgroup.CompactifiedQuotient.laurentQExpansion_apply]
  simp only [cuspDatumInftyX1_width, cuspDatumInftyX1_scaling, inv_one, one_smul]
  congr 1; funext z
  exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (by simp)

/-- The modular invariant $j$ is transcendental over $\mathbb{C}$ in $\mathcal{M}(X_1(M))$. -/
theorem transcendental_jFuncX1 (M : ℕ) [NeZero M] : Transcendental ℂ (jFuncX1 M) := by
  let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) :=
    ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ : IsScalarTower ℂ (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) :=
    ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
  rw [jFuncX1_eq_algebraMap_X M]
  exact (transcendental_algebraMap_iff
    (by rw [algebraMap_ratFuncX1 M]; exact ratFuncHomX1_injective M)).mpr
      (RatFunc.transcendental_X (K := ℂ))

private lemma ratFunc_algHom_ext {E : Type*} [Field E] [Algebra ℂ E]
    {φ ψ : RatFunc ℂ →ₐ[ℂ] E} (hX : φ RatFunc.X = ψ RatFunc.X) : φ = ψ := by
  have hpoly : φ.comp (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)) =
      ψ.comp (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)) := by
    apply Polynomial.algHom_ext; simpa [RatFunc.algebraMap_X] using hX
  ext r
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀]
  have h1 := AlgHom.congr_fun hpoly r.num
  have h2 := AlgHom.congr_fun hpoly r.denom
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at h1 h2
  rw [h1, h2]

/-- The `RatFunc ℂ`-algebra structure on $\mathcal{M}(X_1(M))$ generated by `jFuncX1 M` coincides
with `ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M`. -/
theorem ratFuncAlgebraOfTranscendental_jFuncX1_eq (M : ℕ) [NeZero M] :
    ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M) =
      ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M := by
  let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) :=
    ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ : IsScalarTower ℂ (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) :=
    ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
  apply Algebra.algebra_ext; intro r
  let φ : RatFunc ℂ →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 M) :=
    ℂ⟮jFuncX1 M⟯.val.comp (RatFunc.algEquivOfTranscendental (jFuncX1 M)
      (transcendental_jFuncX1 M)).toAlgHom
  have hφ : φ = ratFuncHomX1 M := by
    apply ratFunc_algHom_ext
    simp only [φ, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      RatFunc.algEquivOfTranscendental_X, IntermediateField.coe_val]
    rw [jFuncX1_eq_algebraMap_X M, algebraMap_ratFuncX1 M]; rfl
  rw [algebraMap_ratFuncAlgebraOfTranscendental_apply, algebraMap_ratFuncX1 M]
  exact AlgHom.congr_fun hφ r

/-- The extension $\mathcal{M}(X_1(M)) / \mathbb{C}(j)$ is separable. -/
instance instIsSeparableAdjoinJFuncX1 (M : ℕ) [NeZero M] :
    Algebra.IsSeparable ℂ⟮jFuncX1 M⟯ (RiemannSurface.MeromorphicFunction (X1 M)) := by
  let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) :=
    ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ : IsScalarTower ℂ (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) :=
    ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
  have hsep : Algebra.IsSeparable (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) :=
    Algebra.IsSeparable.of_integral (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M))
  rw [jFuncX1_eq_algebraMap_X M]
  exact (TauCeti.isSeparable_adjoin_algebraMap_X_iff (k := ℂ)
    (F := RiemannSurface.MeromorphicFunction (X1 M))).mpr hsep

/-! ### 3. Weight-$14$ Modular Forms and Meromorphic Quotient `cuspFormQuotientJ` -/

/-- Level-$\Gamma_1(M)$ restriction of $E_4$. -/
def E4Gamma1 (M : ℕ) : ModularForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4 :=
  ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₄

/-- Level-$\Gamma_1(M)$ restriction of $E_6$. -/
def E6Gamma1 (M : ℕ) : ModularForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 6 :=
  ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₆

/-- Level-$\Gamma_1(M)$ restriction of $\Delta$. -/
def discGamma1 (M : ℕ) : ModularForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 12 :=
  ModularForm.restrict (Subgroup.map_le_range _ _)
    (CuspForm.toModularFormₗ CuspForm.discriminant)

/-- Weight-$14$ denominator modular form $E_4^2 E_6$ on $\Gamma_1(M)$. -/
def serreDerivJDenMF (M : ℕ) :
    ModularForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 14 :=
  (((E4Gamma1 M).mul (E4Gamma1 M)).mul (E6Gamma1 M)).mcast (by omega)

/-- Weight-$14$ numerator modular form $-F \cdot \Delta$ on $\Gamma_1(M)$ attached to a
weight-$2$ cusp form $F \in S_2(\Gamma_1(M))$. -/
def cuspFormNumMF (M : ℕ) (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    ModularForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 14 :=
  -(((CuspForm.toModularFormₗ F).mul (discGamma1 M)).mcast (by omega))

@[simp]
theorem serreDerivJDenMF_apply (M : ℕ) (z : ℍ) :
    serreDerivJDenMF M z = ModularForm.E₄ z ^ 2 * ModularForm.E₆ z := by
  unfold serreDerivJDenMF E4Gamma1 E6Gamma1
  simp only [ModularForm.coe_mcast, ModularForm.coe_mul, Pi.mul_apply, ModularForm.coe_restrict]
  ring

@[simp]
theorem cuspFormNumMF_apply (M : ℕ)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (z : ℍ) :
    cuspFormNumMF M F z = -(F z * ModularForm.discriminant z) := by
  unfold cuspFormNumMF discGamma1
  change -((CuspForm.toModularFormₗ F).mul
    (ModularForm.restrict _ (CuspForm.toModularFormₗ CuspForm.discriminant)) z) = _
  rw [ModularForm.coe_mul, Pi.mul_apply, ModularForm.coe_restrict,
    CuspForm.toModularFormₗ_apply, CuspForm.toModularFormₗ_apply, CuspForm.coe_discriminant]

/-- Underlying meromorphic function `g_F = -(F * Δ) / (E₄² E₆)` on `X₁(M)`. -/
def cuspFormQuotientJFun (M : ℕ) [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    RiemannSurface.MeromorphicFunction (X1 M) :=
  Subgroup.compactifiedQuotientComap (Subgroup.detOnePSLImage_map_mapGL (Gamma1 M)).symm.le
    (_root_.ModularForm.exists_meromorphicFunction_div (cuspFormNumMF M F)
      (serreDerivJDenMF M)).choose

private lemma cuspFormQuotientJFun_eventuallyEq (M : ℕ) [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (z₀ : ℍ) :
    ∀ᶠ z : ℍ in 𝓝[≠] z₀,
      cuspFormQuotientJFun M F (.ofQuotient (Quotient.mk _ z)) =
        ((-(F z * ModularForm.discriminant z) / (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) : ℂ) :
          OnePoint ℂ) := by
  filter_upwards [(_root_.ModularForm.exists_meromorphicFunction_div (cuspFormNumMF M F)
    (serreDerivJDenMF M)).choose_spec.1 z₀] with z hz
  unfold cuspFormQuotientJFun
  rw [Subgroup.compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient,
    TauCeti.Setoid.map_of_le_mk, hz, cuspFormNumMF_apply, serreDerivJDenMF_apply]

/-- Pointwise value of `cuspFormQuotientJFun M F` away from the zeros of $E_4$ and $E_6$. -/
theorem cuspFormQuotientJFun_ofQuotient_mk_of_ne_zero (M : ℕ) [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (z : ℍ)
    (hE4 : ModularForm.E₄ z ≠ 0) (hE6 : ModularForm.E₆ z ≠ 0) :
    cuspFormQuotientJFun M F (.ofQuotient (Quotient.mk _ z)) =
      ((-(F z * ModularForm.discriminant z) / (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) : ℂ) :
        OnePoint ℂ) := by
  have hden : serreDerivJDenMF M z ≠ 0 := by
    rw [serreDerivJDenMF_apply]; exact mul_ne_zero (pow_ne_zero 2 hE4) hE6
  have hspec := (_root_.ModularForm.exists_meromorphicFunction_div (cuspFormNumMF M F)
    (serreDerivJDenMF M)).choose_spec.2 z hden
  unfold cuspFormQuotientJFun
  rw [Subgroup.compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient,
    TauCeti.Setoid.map_of_le_mk, hspec, cuspFormNumMF_apply, serreDerivJDenMF_apply]

/-- Modulus formula `‖qParam h τ‖ = exp (-2π Im(τ) / h)` on the upper half-plane. -/
theorem norm_qParam_eq_exp (h : ℝ) (τ : ℍ) :
    ‖Function.Periodic.qParam h (τ : ℂ)‖ = Real.exp (-2 * Real.pi * τ.im / h) := by
  rw [Function.Periodic.qParam, Complex.norm_exp]; congr 1
  rw [Complex.div_ofReal_re]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, UpperHalfPlane.im]
    ring
  rw [hre]

private lemma laurentQExpansion_cuspFormQuotientJFun (M : ℕ) [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)
        (cuspFormQuotientJFun M F) =
      -(((qExpansion 1 F : LaurentSeries ℂ) *
          (qExpansion 1 ModularForm.discriminant : LaurentSeries ℂ)) /
        ((qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ^ 2 *
          (qExpansion 1 ModularForm.E₆ : LaurentSeries ℂ))) := by
  rw [Subgroup.CompactifiedQuotient.laurentQExpansion_apply]
  simp only [cuspDatumInftyX1_width, cuspDatumInftyX1_scaling, inv_one, one_smul]
  have hE4_an := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL
  have hE6_an := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆ one_pos
    one_mem_strictPeriods_SL
  have hΔ_an := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hF_an := ModularFormClass.analyticAt_cuspFunction_zero F one_pos
    (one_mem_strictPeriods_Gamma1 M)
  have hE46_ev : ∀ᶠ z : ℍ in atImInfty, ModularForm.E₄ z ≠ 0 ∧ ModularForm.E₆ z ≠ 0 :=
    ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).eventually_ne one_ne_zero).and
      ((EisensteinSeries.tendsto_E_atImInfty (k := 6)).eventually_ne one_ne_zero)
  have hcusp_eq : cuspFunction 1 (fun z : ℍ ↦
      (cuspFormQuotientJFun M F).finitePart (.ofQuotient (Quotient.mk _ z))) =ᶠ[𝓝[≠] 0]
      cuspFunction 1 (⇑(cuspFormNumMF M F) / ⇑(serreDerivJDenMF M)) := by
    obtain ⟨B, -, hB⟩ := (atImInfty_basis.eventually_iff).mp hE46_ev
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * max B 1)))]
      with q hq0 hqb
    have hlt_exp : ‖q‖ < Real.exp (-2 * Real.pi * max B 1) := mem_ball_zero_iff.mp hqb
    have hlt1 : ‖q‖ < 1 := lt_of_lt_of_le hlt_exp (Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ max B 1 := le_trans zero_le_one (le_max_right B 1)
      nlinarith [Real.pi_pos]))
    let τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hlt1 hq0⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    have hnorm_q := norm_qParam_eq_exp 1 τ; rw [div_one] at hnorm_q
    rw [← hqτ, hnorm_q, Real.exp_lt_exp] at hlt_exp
    have hB_le : B ≤ τ.im :=
      le_of_lt (lt_of_le_of_lt (le_max_left B 1) (by nlinarith [Real.pi_pos]))
    obtain ⟨h4, h6⟩ := hB hB_le
    have hof : (ofComplex (Function.Periodic.invQParam 1 q) : ℍ) = τ :=
      ofComplex_apply_of_im_pos τ.im_pos
    rw [UpperHalfPlane.cuspFunction, UpperHalfPlane.cuspFunction,
      Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
      Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
    simp only [Function.comp_apply, Pi.div_apply, hof, cuspFormNumMF_apply, serreDerivJDenMF_apply]
    exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      (cuspFormQuotientJFun_ofQuotient_mk_of_ne_zero M F τ h4 h6)
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_congr hcusp_eq]
  have hnum_an := ModularFormClass.analyticAt_cuspFunction_zero (cuspFormNumMF M F) one_pos
    (one_mem_strictPeriods_Gamma1 M)
  have hden_an := ModularFormClass.analyticAt_cuspFunction_zero (serreDerivJDenMF M) one_pos
    (one_mem_strictPeriods_Gamma1 M)
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_div hnum_an.meromorphicAt hden_an.meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hnum_an,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hden_an]
  have hqnum : qExpansion 1 (cuspFormNumMF M F) =
      -(qExpansion 1 F * qExpansion 1 ModularForm.discriminant) := by
    have hFΔ : AnalyticAt ℂ (cuspFunction 1 (⇑F * ⇑CuspForm.discriminant)) 0 := by
      rw [UpperHalfPlane.cuspFunction_mul hF_an.continuousAt hΔ_an.continuousAt]
      exact hF_an.mul hΔ_an
    have h1 : (⇑(cuspFormNumMF M F) : ℍ → ℂ) = -(⇑F * ⇑CuspForm.discriminant) := by
      funext z; simp [CuspForm.coe_discriminant]
    rw [h1, qExpansion_neg_of_analyticAt hFΔ, UpperHalfPlane.qExpansion_mul hF_an hΔ_an,
      CuspForm.coe_discriminant]
  have hqden : qExpansion 1 (serreDerivJDenMF M) =
      qExpansion 1 ModularForm.E₄ ^ 2 * qExpansion 1 ModularForm.E₆ := by
    have hE4sq : AnalyticAt ℂ (cuspFunction 1 (⇑ModularForm.E₄ ^ 2)) 0 := by
      rw [TauCeti.UpperHalfPlane.cuspFunction_pow hE4_an.continuousAt 2]; exact hE4_an.pow 2
    have h1 : (⇑(serreDerivJDenMF M) : ℍ → ℂ) = ⇑ModularForm.E₄ ^ 2 * ⇑ModularForm.E₆ := by
      funext z; simp
    rw [h1, UpperHalfPlane.qExpansion_mul hE4sq hE6_an,
      TauCeti.UpperHalfPlane.qExpansion_pow hE4_an 2]
  rw [hqnum, hqden, map_neg, map_mul, map_mul, map_pow]
  exact neg_div (R := LaurentSeries ℂ) _ _

/-- **Meromorphic quotient $g_F := F / Dj = -(F \cdot \Delta) / (E_4^2 E_6)$** in
$\mathcal{M}(X_1(M))$ as a $\mathbb{C}$-linear map from weight-two cusp forms $S_2(\Gamma_1(M))$
into $\mathcal{M}(X_1(M))$. -/
def cuspFormQuotientJ (M : ℕ) [NeZero M] :
    CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 →ₗ[ℂ]
      RiemannSurface.MeromorphicFunction (X1 M) where
  toFun := cuspFormQuotientJFun M
  map_add' F₁ F₂ := by
    apply Subgroup.CompactifiedQuotient.laurentQExpansion_injective (cuspDatumInftyX1 M)
    rw [map_add, laurentQExpansion_cuspFormQuotientJFun, laurentQExpansion_cuspFormQuotientJFun,
      laurentQExpansion_cuspFormQuotientJFun, FunLike.coe_add,
      ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1 M)]
    simp only [map_add]; ring
  map_smul' c F := by
    apply Subgroup.CompactifiedQuotient.laurentQExpansion_injective (cuspDatumInftyX1 M)
    rw [RingHom.id_apply, Algebra.smul_def, map_mul, AlgHom.commutes,
      laurentQExpansion_cuspFormQuotientJFun, laurentQExpansion_cuspFormQuotientJFun,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1 M)]
    have hsmul : ((c • qExpansion 1 F : PowerSeries ℂ) : LaurentSeries ℂ) =
        algebraMap ℂ (LaurentSeries ℂ) c * (qExpansion 1 F : LaurentSeries ℂ) := by
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
      ext n; cases n <;> simp
    rw [hsmul]; ring

theorem cuspFormQuotientJ_eventuallyEq (M : ℕ) [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (z₀ : ℍ) :
    ∀ᶠ z : ℍ in 𝓝[≠] z₀,
      cuspFormQuotientJ M F (.ofQuotient (Quotient.mk _ z)) =
        ((-(F z * ModularForm.discriminant z) / (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) : ℂ) :
          OnePoint ℂ) :=
  cuspFormQuotientJFun_eventuallyEq M F z₀

theorem cuspFormQuotientJ_apply_ofQuotient_mk_of_ne_zero (M : ℕ) [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (z : ℍ)
    (hE4 : ModularForm.E₄ z ≠ 0) (hE6 : ModularForm.E₆ z ≠ 0) :
    cuspFormQuotientJ M F (.ofQuotient (Quotient.mk _ z)) =
      (-(F z * ModularForm.discriminant z) / (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) : ℂ) :=
  cuspFormQuotientJFun_ofQuotient_mk_of_ne_zero M F z hE4 hE6

theorem cuspFormQuotientJ_ofQuotient_mk (M : ℕ) [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (z : ℍ)
    (hE4 : ModularForm.E₄ z ≠ 0) (hE6 : ModularForm.E₆ z ≠ 0) :
    cuspFormQuotientJ M F (.ofQuotient (Quotient.mk _ z)) =
      ((F z / Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j z : ℂ) : OnePoint ℂ) := by
  change cuspFormQuotientJFun M F _ = _
  rw [cuspFormQuotientJFun_ofQuotient_mk_of_ne_zero M F z hE4 hE6, normalizedDerivOfComplex_j]
  congr 1; field_simp [ModularForm.discriminant_ne_zero z, hE4, hE6]

theorem laurentQExpansion_cuspFormQuotientJ (M : ℕ) [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)
        (cuspFormQuotientJ M F) =
      -(((qExpansion 1 F : LaurentSeries ℂ) *
          (qExpansion 1 ModularForm.discriminant : LaurentSeries ℂ)) /
        ((qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ^ 2 *
          (qExpansion 1 ModularForm.E₆ : LaurentSeries ℂ))) :=
  laurentQExpansion_cuspFormQuotientJFun M F

/-- **Injectivity of `cuspFormQuotientJ`**: the quotient $g_F = F / Dj$ uniquely determines the
weight-two cusp form $F$. -/
theorem cuspFormQuotientJ_injective (M : ℕ) [NeZero M] :
    Function.Injective (cuspFormQuotientJ M) := by
  rw [injective_iff_map_eq_zero]; intro F hF
  have hL := congrArg (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)) hF
  rw [map_zero, laurentQExpansion_cuspFormQuotientJ, neg_eq_zero, div_eq_zero_iff] at hL
  have hden : (qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ^ 2 *
      (qExpansion 1 ModularForm.E₆ : LaurentSeries ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 laurentQExpansion_E4_ne_zero) laurentQExpansion_E6_ne_zero
  have hFq : (qExpansion 1 F : LaurentSeries ℂ) = 0 :=
    (mul_eq_zero.mp (hL.resolve_right hden)).resolve_right laurentQExpansion_discriminant_ne_zero
  have hFps : qExpansion 1 F = 0 := by
    ext n
    have hn := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff (n : ℤ)) hFq
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_zero] at hn
    simpa using hn
  exact CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1 M)
    (by simpa [FunLike.coe_zero, UpperHalfPlane.qExpansion_zero] using hFps)

/-- **Algebraic descent of `cuspFormQuotientJ`**: if every $q$-expansion coefficient of $F$ lies
in a subfield $K \subseteq \mathbb{C}$, then `cuspFormQuotientJ M F` lies in the arithmetic
subfield `coeffSubfield (cuspDatumInftyX1 M) K`. -/
theorem cuspFormQuotientJ_mem_coeffSubfield (M : ℕ) [NeZero M] (K : Subfield ℂ)
    {F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2}
    (hF : ∀ n : ℕ, (qExpansion 1 F).coeff n ∈ K) :
    cuspFormQuotientJ M F ∈ Subgroup.CompactifiedQuotient.coeffSubfield (cuspDatumInftyX1 M) K := by
  have hps_mem (p : PowerSeries ℂ) (hp : ∀ n : ℕ, p.coeff n ∈ K) :
      ∃ ψ : LaurentSeries K, HahnSeries.mapRingHom K.subtype ψ = (p : LaurentSeries ℂ) := by
    refine ⟨((PowerSeries.mk fun n ↦ (⟨p.coeff n, hp n⟩ : K)) : LaurentSeries K), ?_⟩
    ext n; cases n with
    | ofNat k =>
      rw [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, Int.ofNat_eq_natCast,
        HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_mk]
      rfl
    | negSucc k =>
      rw [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff]
      have hneg : Int.negSucc k < 0 := Int.negSucc_lt_zero k
      have h0 (R : Type) [CommRing R] (q : PowerSeries R) :
          ((q : LaurentSeries R).coeff (Int.negSucc k)) = 0 :=
        (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨q, rfl⟩) _ hneg
      rw [h0 K _, h0 ℂ p, map_zero]
  obtain ⟨ψF, hψF⟩ := hps_mem (qExpansion 1 F) hF
  obtain ⟨ψΔ, hψΔ⟩ := hps_mem (qExpansion 1 ModularForm.discriminant) fun n ↦ by
    obtain ⟨m, hm⟩ := TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n
    exact hm ▸ intCast_mem K m
  obtain ⟨ψE4, hψE4⟩ := hps_mem (qExpansion 1 ModularForm.E₄) fun n ↦ by
    obtain ⟨m, hm⟩ := TauCeti.ModularForm.exists_E₄_qExpansion_coeff_eq_intCast n
    exact hm ▸ intCast_mem K m
  obtain ⟨ψE6, hψE6⟩ := hps_mem (qExpansion 1 ModularForm.E₆) fun n ↦ by
    rw [TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map]; exact intCast_mem K _
  rw [Subgroup.CompactifiedQuotient.mem_coeffSubfield_iff_exists_mapRingHom_eq]
  refine ⟨-(ψF * ψΔ / (ψE4 ^ 2 * ψE6)), ?_⟩
  rw [laurentQExpansion_cuspFormQuotientJ]
  simp only [map_neg, map_div₀, map_mul, map_pow, hψF, hψΔ, hψE4, hψE6]

/-- **Product identity at the cusp $\infty$** for the meromorphic quotient
`g_F = cuspFormQuotientJ M F`:
`(laurentQExpansion g_F) * (laurentQExpansion (jFuncX1 M))' = q⁻¹ * qExpansion 1 F`. -/
theorem qExpansion_cuspFormToRegularDiff {M : ℕ} [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)
        (cuspFormQuotientJ M F) *
      LaurentSeries.derivative ℂ
        (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M) (jFuncX1 M)) =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) * (qExpansion 1 F : LaurentSeries ℂ) := by
  rw [laurentQExpansion_cuspFormQuotientJ, laurentQExpansion_jFuncX1]
  have hdj := congrArg (HahnSeries.single (-1 : ℤ) (1 : ℂ) * ·) laurentQExpansion_deriv_j
  have h1 : HahnSeries.single (-1 : ℤ) (1 : ℂ) *
      (HahnSeries.single (1 : ℤ) (1 : ℂ) *
        LaurentSeries.derivative ℂ
          (TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j)) =
      LaurentSeries.derivative ℂ
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j) := by
    rw [← mul_assoc, HahnSeries.single_mul_single]; norm_num
  rw [h1] at hdj; rw [hdj]
  field_simp [laurentQExpansion_E4_ne_zero, laurentQExpansion_E6_ne_zero,
    laurentQExpansion_discriminant_ne_zero]

/-- Coefficientwise form of `qExpansion_cuspFormToRegularDiff`: for every `n : ℕ`, the `q^n`
coefficient of `g_F * (dj/dq)` equals the Fourier coefficient `a_{n+1}(F)`. -/
theorem coeff_qExpansion_cuspFormToRegularDiff {M : ℕ} [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (n : ℕ) :
    (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)
        (cuspFormQuotientJ M F) *
      LaurentSeries.derivative ℂ
        (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M) (jFuncX1 M))).coeff
        (n : ℤ) =
      (qExpansion 1 F).coeff (n + 1) := by
  rw [qExpansion_cuspFormToRegularDiff, HahnSeries.coeff_single_mul]
  have hsub : (n : ℤ) - (-1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hsub, one_mul, HahnSeries.ofPowerSeries_apply_coeff]

end PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
