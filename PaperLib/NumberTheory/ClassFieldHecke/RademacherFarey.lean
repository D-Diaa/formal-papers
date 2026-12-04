module

public import PaperLib.NumberTheory.ModularForms.FaberPolynomial

import PaperLib.NumberTheory.Farey.Neighbors
import PaperLib.NumberTheory.Modular.FordCircle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.UpperHalfPlane.Primitive

/-!
# Farey–Ford Dissection for Faber Polynomials in the Modular $j$-Invariant

This module develops the holomorphic primitive and Farey–Ford circle dissection for the Faber
polynomials $\Phi_d(j(\tau))$ ($d \ge 1$) of the modular $j$-invariant:

1. **Holomorphic part and $q$-expansion**: decomposes
   $\Phi_d(j(\tau)) = e^{-2\pi i d \tau} + g_d(\tau)$ with $g_d$ holomorphic and vanishing at
   $i\infty$, establishes absolute convergence of the $q$-expansion of $g_d$ along
   $\mathrm{Im}(\tau) = 1$, and expresses $[q^n]\,\Phi_d(j)$ ($n \ge 1$) as a horizontal
   integral $\int_0^1 \Phi_d(j(x + i)) e^{-2\pi i n(x + i)}\,dx$.
2. **Global primitive on $\mathbb{H}$**: constructs $P_{d,n}(\tau)$ via the wedge integral on
   $\mathbb{H}$ with period $P_{d,n}(\tau + 1) - P_{d,n}(\tau) = [q^n]\,\Phi_d(j)$.
3. **Ford-circle arcs and Farey dissection**: proves the exact Farey–Ford dissection identity
   expressing $[q^n]\,\Phi_d(j)$ as a finite sum of Ford-circle arc integrals indexed by
   $1 \le c \le N$ and $v \in (\mathbb{Z}/c\mathbb{Z})^\times$ for every Farey order $N \ge 1$.

## Main declarations

- `TauCeti.faberFun`, `TauCeti.faberHoloPart`, `TauCeti.fordUnitIntegrand`, `TauCeti.uniqueLiftIcc`
- `TauCeti.faberCoeff_eq_sum_farey_ford`
-/

public section

open Complex Filter Finset MeasureTheory Real Set Topology UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups UpperHalfPlane

namespace TauCeti

/-! ### 1. Faber Function, Holomorphic Part, and $q$-Expansion -/

/-- The modular function $\tau \mapsto \Phi_d(j(\tau))$ attached to the $d$-th Faber polynomial. -/
noncomputable def faberFun (d : ℕ) (τ : ℍ) : ℂ :=
  Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly d)

/-- The holomorphic part $g_d(\tau) = \Phi_d(j(\tau)) - e^{-2\pi i d\tau}$ vanishing at
$i\infty$. -/
noncomputable def faberHoloPart (d : ℕ) (τ : ℍ) : ℂ :=
  faberFun d τ - Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (τ : ℂ))

@[simp]
theorem faberFun_apply (d : ℕ) (τ : ℍ) :
    faberFun d τ = Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly d) := by
  rfl

@[simp]
theorem faberHoloPart_apply (d : ℕ) (τ : ℍ) :
    faberHoloPart d τ =
      faberFun d τ - Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (τ : ℂ)) := by
  rfl

theorem faberFun_eq_exp_add_faberHoloPart (d : ℕ) (τ : ℍ) :
    faberFun d τ =
      Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (τ : ℂ)) + faberHoloPart d τ := by
  simp [faberHoloPart_apply]

theorem im_neg_div_sub_add_I (a : ℤ) (c : ℕ) (u : ℝ) :
    0 < (-(a : ℂ) / (c : ℂ) - (u : ℂ) + Complex.I).im := by
  rw [show -(a : ℂ) / (c : ℂ) - (u : ℂ) = (((-(a : ℝ) / (c : ℝ) - u : ℝ) : ℂ)) by push_cast; rfl]
  simp

private lemma faberFun_smul (d : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    faberFun d (γ • τ) = faberFun d τ := by
  simp [faberFun]

private lemma faberFun_add_int (d : ℕ) (k : ℤ) (τ : ℍ) :
    faberFun d ⟨(τ : ℂ) + (k : ℂ), by simpa using τ.im_pos⟩ = faberFun d τ := by
  have hT := faberFun_smul d (ModularGroup.T ^ k) τ
  have hcoe : ((ModularGroup.T ^ k • τ : ℍ) : ℂ) = (τ : ℂ) + (k : ℂ) := by
    rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
    simp [add_comm]
  have hEq : (ModularGroup.T ^ k • τ : ℍ) = ⟨(τ : ℂ) + (k : ℂ), by simpa using τ.im_pos⟩ :=
    UpperHalfPlane.ext hcoe
  rwa [hEq] at hT

private lemma faberFun_mdiff (d : ℕ) : MDiff (faberFun d) := by
  have hP := Polynomial.mdifferentiable_aeval_j
    ((ModularForm.jFaberPoly d).map (Int.castRingHom ℂ))
  have heq : faberFun d = fun τ : ℍ ↦
      Polynomial.aeval (TauCeti.ModularForm.j τ)
        ((ModularForm.jFaberPoly d).map (Int.castRingHom ℂ)) := by
    ext τ
    simp only [faberFun, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  rwa [heq]

private lemma faberHoloPart_periodic (d : ℕ) :
    Function.Periodic ((faberHoloPart d) ∘ UpperHalfPlane.ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have h1 : faberFun d ((1 : ℝ) +ᵥ τ) = faberFun d τ := by
    rw [← UpperHalfPlane.modular_T_smul]
    exact faberFun_smul d ModularGroup.T τ
  have h2 :
      Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (τ : ℂ)) := by
    rw [UpperHalfPlane.coe_vadd, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add]
    have hper : Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ)) = 1 := by
      have heq : -2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) =
          ((-(d : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [Int.cast_neg, Int.cast_natCast]; ring
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [hper, one_mul]
  simp only [faberHoloPart, h1, h2]

private lemma faberHoloPart_mdiff (d : ℕ) : MDiff (faberHoloPart d) := by
  have hexp : MDiff fun τ : ℍ ↦ Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (τ : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := fun z : ℂ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * z)) (by fun_prop) fun z hz ↦ ?_
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact (faberFun_mdiff d).sub hexp

private lemma faberHoloPart_isBoundedAtImInfty {d : ℕ} (hd : 1 ≤ d) :
    UpperHalfPlane.IsBoundedAtImInfty (faberHoloPart d) :=
  (ModularForm.tendsto_aeval_j_jFaberPoly_sub_exp_atImInfty hd).isBigO_one ℝ

private lemma qExpansion_faberHoloPart_coeff_eq {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m =
      if m = 0 then 0 else (UpperHalfPlane.laurentQExpansion 1 (faberFun d)).coeff (m : ℤ) := by
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (faberHoloPart d)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos (faberHoloPart_periodic d)
      (faberHoloPart_mdiff d) (faberHoloPart_isBoundedAtImInfty hd)
  let qInvPow : ℍ → ℂ := fun τ ↦ (Function.Periodic.qParam 1 (τ : ℂ) ^ d)⁻¹
  have hq_eq : ∀ τ : ℍ,
      qInvPow τ = Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (τ : ℂ)) := by
    intro τ
    simp only [qInvPow, Function.Periodic.qParam, Complex.ofReal_one, div_one,
      ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; ring
  have hholo_eq : faberHoloPart d = faberFun d - qInvPow := by
    ext τ; simp [faberHoloPart, hq_eq τ]
  have hq1 := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow 1 d
  have hq_mer : MeromorphicAt (UpperHalfPlane.cuspFunction 1 qInvPow) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv hq1.meromorphicAt
  have hf_mer : MeromorphicAt (UpperHalfPlane.cuspFunction 1 (faberFun d)) 0 :=
    Polynomial.meromorphicAt_cuspFunction_aeval_j (ModularForm.jFaberPoly d)
  have hq_laurent : UpperHalfPlane.laurentQExpansion 1 qInvPow =
      HahnSeries.single (-(d : ℤ)) 1 := by
    rw [show qInvPow = (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ) ^ d)⁻¹ from rfl,
      TauCeti.UpperHalfPlane.laurentQExpansion_inv hq1.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hq1,
      TauCeti.UpperHalfPlane.qExpansion_qParam_pow one_pos d,
      HahnSeries.ofPowerSeries_X_pow]
    exact inv_eq_of_mul_eq_one_right (by simp [HahnSeries.single_mul_single])
  have hlaur :
      UpperHalfPlane.laurentQExpansion 1 (faberHoloPart d) =
        ((UpperHalfPlane.qExpansion 1 (faberHoloPart d) : PowerSeries ℂ) : LaurentSeries ℂ) :=
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han
  have hcoeff := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff (m : ℤ)) hlaur
  rw [PowerSeries.coeff_coe, Int.natAbs_natCast,
    ite_eq_right (not_lt.mpr (Int.natCast_nonneg m))] at hcoeff
  rw [hholo_eq, TauCeti.UpperHalfPlane.laurentQExpansion_sub hf_mer hq_mer,
    HahnSeries.coeff_sub, hq_laurent, HahnSeries.coeff_single, ← hholo_eq] at hcoeff
  have hne : (m : ℤ) ≠ -(d : ℤ) := by omega
  rw [ite_eq_right hne, sub_zero] at hcoeff
  rw [← hcoeff]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [↓reduceIte, Nat.cast_zero]
    have h0 := ModularForm.laurentQExpansion_aeval_j_jFaberPoly_coeff_of_nonpos d
      (show (0 : ℤ) ≤ 0 from le_rfl)
    have h0ne : (0 : ℤ) ≠ -(d : ℤ) := by omega
    rw [ite_eq_right h0ne] at h0
    exact h0
  · simp [hm0]

/-- Absolute summability of the Fourier coefficients of the holomorphic part $g_d$ weighted by
$e^{-2\pi m}$. -/
theorem summable_norm_faberHoloPart_coeff_mul_exp {d : ℕ} (hd : 1 ≤ d) :
    Summable fun m : ℕ ↦
      ‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
        Real.exp (-2 * Real.pi * (m : ℝ)) := by
  have hnorm : ‖(Real.exp (-Real.pi) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hsum := UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos (faberHoloPart_periodic d)
    (faberHoloPart_mdiff d) (faberHoloPart_isBoundedAtImInfty hd) hnorm
  have hlim : Tendsto
      (fun m : ℕ ↦ ‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
        Real.exp (-Real.pi) ^ m)
      atTop (𝓝 0) := by
    have h0 := hsum.summable.tendsto_atTop_zero.norm
    rw [norm_zero] at h0
    refine h0.congr fun m ↦ ?_
    rw [smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hgeom : Summable fun m : ℕ ↦ Real.exp (-Real.pi) ^ m :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with m hm
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hm
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (-2 * Real.pi * (m : ℝ)) =
      Real.exp (-Real.pi) ^ m * Real.exp (-Real.pi) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  calc ‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ * Real.exp (-Real.pi) ^ m *
          Real.exp (-Real.pi) ^ m
      ≤ 1 * Real.exp (-Real.pi) ^ m := mul_le_mul_of_nonneg_right hm.le (by positivity)
    _ = Real.exp (-Real.pi) ^ m := one_mul _

/-- Convergent $q$-expansion of the holomorphic part $g_d$ along the horizontal line
$\mathrm{Im}(\tau) = 1$. -/
theorem hasSum_faberHoloPart_on_im_one {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    HasSum
      (fun m : ℕ ↦ (UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((x : ℂ) + Complex.I)))
      (faberHoloPart d ⟨(x : ℂ) + Complex.I, by simp⟩) := by
  have h := UpperHalfPlane.hasSum_qExpansion one_pos (faberHoloPart_periodic d)
    (faberHoloPart_mdiff d) (faberHoloPart_isBoundedAtImInfty hd) ⟨(x : ℂ) + Complex.I, by simp⟩
  refine h.congr_fun fun m ↦ ?_
  simp only [smul_eq_mul, Function.Periodic.qParam, Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul]
  congr 2; ring

private lemma faberCoeff_eq_intervalIntegral {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (UpperHalfPlane.laurentQExpansion 1 (faberFun d)).coeff (n : ℤ) =
      ∫ x in (0 : ℝ)..1,
        faberFun d ⟨(x : ℂ) + Complex.I, by simp⟩ *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) := by
  have hq := UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral one_pos (faberHoloPart_periodic d)
    (faberHoloPart_mdiff d) (faberHoloPart_isBoundedAtImInfty hd) n one_pos
  have hn0 : n ≠ 0 := by omega
  rw [qExpansion_faberHoloPart_coeff_eq hd n, ite_eq_right hn0] at hq
  simp only [Complex.ofReal_one, div_one, one_mul, UpperHalfPlane.coe_I] at hq
  have hrew :
      (∫ u in (0 : ℝ)..1,
          1 / Function.Periodic.qParam 1 ((u : ℂ) + Complex.I) ^ n *
            faberHoloPart d ⟨(u : ℂ) + Complex.I, by simp⟩) =
        ∫ x in (0 : ℝ)..1,
          (faberFun d ⟨(x : ℂ) + Complex.I, by simp⟩ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) -
            Complex.exp
              (-2 * Real.pi * Complex.I * ((n + d : ℕ) : ℂ) * ((x : ℂ) + Complex.I))) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [faberHoloPart, Function.Periodic.qParam, Complex.ofReal_one, div_one,
      ← Complex.exp_nat_mul, one_div, ← Complex.exp_neg, mul_sub]
    congr 1
    · rw [mul_comm]; congr 2; ring
    · rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcont1 : Continuous fun x : ℝ ↦
      faberFun d ⟨(x : ℂ) + Complex.I, by simp⟩ *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I)) := by
    have hf_diff : DifferentiableOn ℂ (faberFun d ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
      UpperHalfPlane.mdifferentiable_iff.mp (faberFun_mdiff d)
    have hf_cont : Continuous fun x : ℝ ↦ faberFun d ⟨(x : ℂ) + Complex.I, by simp⟩ := by
      have h1 : Continuous fun x : ℝ ↦
          (faberFun d ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + Complex.I) :=
        hf_diff.continuousOn.comp_continuous (by fun_prop) fun x ↦ by simp
      refine h1.congr fun x ↦ ?_
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < ((x : ℂ) + Complex.I).im by simp)]
    exact hf_cont.mul (by fun_prop)
  have hcont2 : Continuous fun x : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * ((n + d : ℕ) : ℂ) * ((x : ℂ) + Complex.I)) := by
    fun_prop
  have hzero :
      (∫ x in (0 : ℝ)..1,
        Complex.exp
          (-2 * Real.pi * Complex.I * ((n + d : ℕ) : ℂ) * ((x : ℂ) + Complex.I))) = 0 := by
    let α : ℂ := -2 * Real.pi * Complex.I * ((n + d : ℕ) : ℂ)
    have hα : α ≠ 0 := by
      have hnd : ((n + d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [α, neg_mul, ne_eq, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
        Complex.ofReal_eq_zero, Real.pi_ne_zero, Complex.I_ne_zero, hnd, or_self, not_false_eq_true]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (α * ((t : ℂ) + Complex.I)) / α)
          (Complex.exp (α * ((x : ℂ) + Complex.I))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ α * ((t : ℂ) + Complex.I)) α x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const Complex.I).const_mul α
      have h2 := h1.cexp.div_const α
      refine h2.congr_deriv ?_
      field_simp [hα]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont2.intervalIntegrable _ _)]
    have hper : Complex.exp (α * ((1 : ℂ) + Complex.I)) =
        Complex.exp (α * ((0 : ℂ) + Complex.I)) := by
      rw [show α * ((1 : ℂ) + Complex.I) = α + α * ((0 : ℂ) + Complex.I) by ring,
        Complex.exp_add]
      have h1 : Complex.exp α = 1 := by
        have hαeq : α = ((-((n + d : ℕ) : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          simp only [α]; rw [Int.cast_neg, Int.cast_natCast]; ring
        rw [hαeq, Complex.exp_int_mul_two_pi_mul_I]
      rw [h1, one_mul]
    simp [hper]
  rw [hq, hrew,
    intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    hzero, sub_zero]

/-! ### 2. Global Holomorphic Primitive on $\mathbb{H}$ and Period Identity -/

private noncomputable def faberIntegrand (d n : ℕ) (z : ℂ) : ℂ :=
  faberFun d (UpperHalfPlane.ofComplex z) *
    Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * z)

private noncomputable def faberPrimitive (d n : ℕ) (z : ℂ) : ℂ :=
  Complex.wedgeIntegral (UpperHalfPlane.I : ℂ) z (faberIntegrand d n)

private lemma faberIntegrand_differentiableOn (d n : ℕ) :
    DifferentiableOn ℂ (faberIntegrand d n) upperHalfPlaneSet := by
  have h1 : DifferentiableOn ℂ (faberFun d ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp (faberFun_mdiff d)
  exact h1.mul (by fun_prop)

private lemma hasDerivAt_faberPrimitive (d n : ℕ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    HasDerivAt (faberPrimitive d n) (faberIntegrand d n z) z :=
  (faberIntegrand_differentiableOn d n).hasDerivAt_wedgeIntegral_upperHalfPlane
    UpperHalfPlane.I hz

private lemma faberIntegrand_add_one (d n : ℕ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    faberIntegrand d n (z + 1) = faberIntegrand d n z := by
  have hz1 : z + 1 ∈ upperHalfPlaneSet := by simpa using hz
  simp only [faberIntegrand, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
    UpperHalfPlane.ofComplex_apply_of_im_pos hz1]
  have h1 : faberFun d ⟨z + 1, hz1⟩ = faberFun d ⟨z, hz⟩ := by
    simpa using faberFun_add_int d 1 ⟨z, hz⟩
  have h2 : Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (z + 1)) =
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * z) := by
    rw [mul_add, mul_one, Complex.exp_add]
    have hper : Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
      have heq : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
          ((-(n : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [Int.cast_neg, Int.cast_natCast]; ring
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [hper, mul_one]
  rw [h1, h2]

private lemma faberPrimitive_add_one_sub {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (τ : ℍ) :
    faberPrimitive d n ((τ : ℂ) + 1) - faberPrimitive d n (τ : ℂ) =
      (UpperHalfPlane.laurentQExpansion 1 (faberFun d)).coeff (n : ℤ) := by
  let Δ : ℂ → ℂ := fun z ↦ faberPrimitive d n (z + 1) - faberPrimitive d n z
  have hΔ_deriv : ∀ z ∈ upperHalfPlaneSet, HasDerivAt Δ 0 z := by
    intro z hz
    have hz1 : z + 1 ∈ upperHalfPlaneSet := by simpa using hz
    have h1 : HasDerivAt (fun w : ℂ ↦ faberPrimitive d n (w + 1))
        (faberIntegrand d n (z + 1)) z := by
      have hc := (hasDerivAt_faberPrimitive d n hz1).comp z ((hasDerivAt_id z).add_const (1 : ℂ))
      rw [mul_one] at hc
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2 := hasDerivAt_faberPrimitive d n hz
    have hsub := h1.sub h2
    rw [faberIntegrand_add_one d n hz, sub_self] at hsub
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hconst : Δ (τ : ℂ) = Δ (UpperHalfPlane.I : ℂ) := by
    have hpre : IsPreconnected upperHalfPlaneSet :=
      (convex_halfSpace_im_gt 0).isPreconnected
    exact isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero hpre
      (fun z hz ↦ (hΔ_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hΔ_deriv z hz).deriv) τ.im_pos (by simp)
  rw [show faberPrimitive d n ((τ : ℂ) + 1) - faberPrimitive d n (τ : ℂ) = Δ (τ : ℂ) from rfl,
    hconst, faberCoeff_eq_intervalIntegral hd hn]
  have hline_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ faberPrimitive d n ((t : ℂ) + Complex.I))
        (faberIntegrand d n ((x : ℂ) + Complex.I)) x := by
    intro x _
    have hx : (x : ℂ) + Complex.I ∈ upperHalfPlaneSet := by simp
    have hC : HasDerivAt (fun w : ℂ ↦ faberPrimitive d n (w + Complex.I))
        (faberIntegrand d n ((x : ℂ) + Complex.I)) (x : ℂ) := by
      have hc := (hasDerivAt_faberPrimitive d n hx).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).add_const Complex.I)
      rw [mul_one] at hc
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hC.comp_ofReal
  have hcont : Continuous fun x : ℝ ↦ faberIntegrand d n ((x : ℂ) + Complex.I) :=
    (faberIntegrand_differentiableOn d n).continuousOn.comp_continuous (by fun_prop)
      fun x ↦ by simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hline_deriv
    (hcont.intervalIntegrable _ _)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_add] at hftc
  have hΔI : Δ (UpperHalfPlane.I : ℂ) =
      faberPrimitive d n (1 + Complex.I) - faberPrimitive d n Complex.I := by
    simp [Δ, add_comm]
  rw [hΔI, ← hftc]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hx : 0 < ((x : ℂ) + Complex.I).im := by simp
  simp [faberIntegrand, UpperHalfPlane.ofComplex_apply_of_im_pos hx]

/-! ### 3. Ford Circle Arc Parametrization and $\mathrm{SL}_2(\mathbb{Z})$ Action -/

private noncomputable def fordArc (h : ℤ) (c : ℕ) (hc : 1 ≤ c) (u : ℝ) : ℍ :=
  ⟨(h : ℂ) / (c : ℂ) + Complex.I / ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ))), by
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hden : ((1 : ℂ) + Complex.I * (u : ℂ)) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have h1 : Complex.I / ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ))) =
        ((u : ℂ) + Complex.I) / (((c : ℝ) ^ 2 * (1 + u ^ 2) : ℝ) : ℂ) := by
      have hreal : (((c : ℝ) ^ 2 * (1 + u ^ 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) hden) hreal]
      push_cast
      linear_combination -(c : ℂ) ^ 2 * (u : ℂ) * Complex.I_sq
    rw [Complex.add_im, h1, Complex.div_ofReal_im]
    have hhc : ((h : ℂ) / (c : ℂ)).im = 0 := by
      rw [show (h : ℂ) / (c : ℂ) = (((h : ℝ) / (c : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_im]
    rw [hhc, zero_add]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add]
    positivity⟩

private def fordSL2Z (h c h' k' : ℤ) (hdet : h * h' - c * k' = 1) : SL(2, ℤ) :=
  ⟨!![-h', k'; c, -h], by simp [Matrix.det_fin_two]; linarith⟩

private lemma fordSL2Z_smul_fordArc {h h' k' : ℤ} {c : ℕ} (hc : 1 ≤ c)
    (hdet : h * h' - (c : ℤ) * k' = 1) (u : ℝ) :
    fordSL2Z h (c : ℤ) h' k' hdet • fordArc h c hc u =
      ⟨(-(h' : ℂ) / (c : ℂ) - (u : ℂ)) + Complex.I, im_neg_div_sub_add_I h' c u⟩ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1u : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hdetC : (h : ℂ) * (h' : ℂ) - (c : ℂ) * (k' : ℂ) = 1 := by exact_mod_cast hdet
  simp only [fordSL2Z, fordArc, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, eq_intCast, Int.cast_neg, Int.cast_natCast, Complex.ofReal_neg,
    Complex.ofReal_natCast, Complex.ofReal_intCast]
  have hden_eq :
      (c : ℂ) * ((h : ℂ) / (c : ℂ) + Complex.I / ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) +
        -(h : ℂ) = Complex.I / ((c : ℂ) * (1 + Complex.I * (u : ℂ))) := by
    field_simp [hcC, h1u]; ring
  have hden_ne :
      (c : ℂ) * ((h : ℂ) / (c : ℂ) + Complex.I / ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) +
        -(h : ℂ) ≠ 0 := by
    rw [hden_eq]; exact div_ne_zero Complex.I_ne_zero (mul_ne_zero hcC h1u)
  rw [div_eq_iff hden_ne, hden_eq]
  field_simp [hcC, h1u]
  linear_combination (-(c : ℂ) * (1 + Complex.I * (u : ℂ))) * hdetC + (-(c : ℂ)) * Complex.I_sq

private lemma fordArc_eq_fordTangencyPoint_left {h₁ h : ℤ} {c₁ c : ℕ} (hc₁ : 1 ≤ c₁) (hc : 1 ≤ c)
    (hdet : h * (c₁ : ℤ) - h₁ * (c : ℤ) = 1) :
    (fordArc h c hc (-(c₁ : ℝ) / (c : ℝ)) : ℂ) =
      (ModularGroup.fordTangencyPoint h₁ (c₁ : ℤ) h (c : ℤ)
        (Int.natCast_pos.mpr hc₁) (Int.natCast_pos.mpr hc) : ℂ) := by
  rw [ModularGroup.coe_fordTangencyPoint]
  simp only [fordArc]
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_ne : (c₁ : ℂ) ^ 2 + (c : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < (c₁ : ℝ) ^ 2 + (c : ℝ) ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hlin_ne : (c : ℂ) - Complex.I * (c₁ : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.natCast_im, mul_zero, sub_self, sub_zero, Complex.zero_re] at hre
    have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    linarith
  have hrew : (1 : ℂ) + Complex.I * ((-(c₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) =
      ((c : ℂ) - Complex.I * (c₁ : ℂ)) / (c : ℂ) := by
    push_cast; field_simp [hcC]; ring
  rw [hrew]
  have hdetC : (h : ℂ) * (c₁ : ℂ) - (h₁ : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
  push_cast
  field_simp [hcC, hlin_ne, hsum_ne]
  linear_combination ((c : ℂ) * (c₁ : ℂ) - Complex.I * (c₁ : ℂ) ^ 2) * hdetC +
    (c : ℂ) * (c₁ : ℂ) * Complex.I_sq

private lemma fordArc_eq_fordTangencyPoint_right {h h₂ : ℤ} {c c₂ : ℕ} (hc : 1 ≤ c) (hc₂ : 1 ≤ c₂)
    (hdet : h₂ * (c : ℤ) - h * (c₂ : ℤ) = 1) :
    (fordArc h c hc ((c₂ : ℝ) / (c : ℝ)) : ℂ) =
      (ModularGroup.fordTangencyPoint h (c : ℤ) h₂ (c₂ : ℤ)
        (Int.natCast_pos.mpr hc) (Int.natCast_pos.mpr hc₂) : ℂ) := by
  rw [ModularGroup.coe_fordTangencyPoint]
  simp only [fordArc]
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_ne : (c : ℂ) ^ 2 + (c₂ : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < (c : ℝ) ^ 2 + (c₂ : ℝ) ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hlin_ne : (c : ℂ) + Complex.I * (c₂ : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.natCast_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
    have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    linarith
  have hrew : (1 : ℂ) + Complex.I * (((c₂ : ℝ) / (c : ℝ) : ℝ) : ℂ) =
      ((c : ℂ) + Complex.I * (c₂ : ℂ)) / (c : ℂ) := by
    push_cast; field_simp [hcC]
  rw [hrew]
  have hdetC : (h₂ : ℂ) * (c : ℂ) - (h : ℂ) * (c₂ : ℂ) = 1 := by exact_mod_cast hdet
  push_cast
  field_simp [hcC, hlin_ne, hsum_ne]
  linear_combination (-(c : ℂ) * (c₂ : ℂ) - Complex.I * (c₂ : ℂ) ^ 2) * hdetC +
    (-(c : ℂ) * (c₂ : ℂ)) * Complex.I_sq

private lemma hasDerivAt_coe_fordArc (h : ℤ) {c : ℕ} (hc : 1 ≤ c) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (fordArc h c hc t : ℂ))
      (1 / ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)) ^ 2)) u := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1u : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hden : HasDerivAt (fun t : ℝ ↦ (c : ℂ) ^ 2 * (1 + Complex.I * (t : ℂ)))
      ((c : ℂ) ^ 2 * Complex.I) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + Complex.I * (t : ℂ)) Complex.I u := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I).const_add 1
    simpa using h1.const_mul ((c : ℂ) ^ 2)
  have hinv := (hden.inv (mul_ne_zero (pow_ne_zero 2 hcC) h1u)).const_mul Complex.I
  have hadd := hinv.const_add ((h : ℂ) / (c : ℂ))
  refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp [fordArc, div_eq_mul_inv])).congr_deriv ?_
  field_simp [hcC, h1u]
  linear_combination -Complex.I_sq

private noncomputable def fordArcIntegrand (d n c : ℕ) (h h' : ℤ) (u : ℝ) : ℂ :=
  faberFun d ⟨(-(h' : ℂ) / (c : ℂ) - (u : ℂ)) + Complex.I, im_neg_div_sub_add_I h' c u⟩ *
    Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (c : ℂ)) *
    Complex.exp ((2 * Real.pi * (n : ℝ) : ℂ) / ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) /
    ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)) ^ 2)

/-- The canonical Ford-circle arc integrand indexed by a modulus $c \ge 1$ and unit
$v \in (\mathbb{Z}/c\mathbb{Z})^\times$. -/
noncomputable def fordUnitIntegrand (d n c : ℕ) (v : (ZMod c)ˣ) (u : ℝ) : ℂ :=
  fordArcIntegrand d n c ((v : ZMod c).val : ℤ) (((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) u

theorem fordUnitIntegrand_apply (d n c : ℕ) (v : (ZMod c)ˣ) (u : ℝ) :
    fordUnitIntegrand d n c v u =
      faberFun d ⟨(-((((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℂ) / (c : ℂ) - (u : ℂ)) +
          Complex.I, im_neg_div_sub_add_I _ c u⟩ *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (((v : ZMod c).val : ℤ) : ℂ) /
          (c : ℂ)) *
        Complex.exp ((2 * Real.pi * (n : ℝ) : ℂ) / ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) /
        ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)) ^ 2) := by
  rfl

private lemma continuous_fordArcIntegrand (d n : ℕ) {c : ℕ} (hc : 1 ≤ c) (h h' : ℤ) :
    Continuous (fordArcIntegrand d n c h h') := by
  have hf_diff : DifferentiableOn ℂ (faberFun d ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp (faberFun_mdiff d)
  have hf_cont : Continuous fun u : ℝ ↦
      faberFun d ⟨(-(h' : ℂ) / (c : ℂ) - (u : ℂ)) + Complex.I, im_neg_div_sub_add_I h' c u⟩ := by
    have h1 : Continuous fun u : ℝ ↦
        (faberFun d ∘ UpperHalfPlane.ofComplex) ((-(h' : ℂ) / (c : ℂ) - (u : ℂ)) + Complex.I) :=
      hf_diff.continuousOn.comp_continuous (by fun_prop) fun u ↦ im_neg_div_sub_add_I h' c u
    refine h1.congr fun u ↦ ?_
    simp only [Function.comp_apply]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_neg_div_sub_add_I h' c u)]
  have hden_ne : ∀ u : ℝ, (c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)) ≠ 0 := fun u ↦
    mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this
  have hden2_ne : ∀ u : ℝ, (c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)) ^ 2 ≠ 0 := fun u ↦
    mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero 2 fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this)
  refine Continuous.div ?_ (by fun_prop) hden2_ne
  refine (hf_cont.mul continuous_const).mul ?_
  exact Complex.continuous_exp.comp (Continuous.div continuous_const (by fun_prop) hden_ne)

theorem continuous_fordUnitIntegrand (d n : ℕ) {c : ℕ} [NeZero c] (v : (ZMod c)ˣ) :
    Continuous (fordUnitIntegrand d n c v) :=
  continuous_fordArcIntegrand d n (Nat.pos_of_ne_zero (NeZero.ne c)) _ _

private lemma fordArcIntegrand_eq_fordUnitIntegrand (d n : ℕ) {c : ℕ} [NeZero c]
    {h h' : ℤ} {v : (ZMod c)ˣ}
    (hh : (h : ZMod c) = (v : ZMod c)) (hh' : (h' : ZMod c) = ↑v⁻¹) (u : ℝ) :
    fordArcIntegrand d n c h h' u = fordUnitIntegrand d n c v u := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hmod1 : h ≡ ((v : ZMod c).val : ℤ) [ZMOD (c : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, hh, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hmod2 : h' ≡ (((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) [ZMOD (c : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, hh', Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨q₁, hq₁⟩ := Int.modEq_iff_dvd.mp hmod1.symm
  obtain ⟨q₂, hq₂⟩ := Int.modEq_iff_dvd.mp hmod2.symm
  have hfun :
      faberFun d ⟨(-(h' : ℂ) / (c : ℂ) - (u : ℂ)) + Complex.I, im_neg_div_sub_add_I h' c u⟩ =
        faberFun d ⟨(-((((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℂ) / (c : ℂ) - (u : ℂ)) +
          Complex.I, im_neg_div_sub_add_I _ c u⟩ := by
    set τ₀ : ℍ := ⟨(-((((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℂ) / (c : ℂ) - (u : ℂ)) +
      Complex.I, im_neg_div_sub_add_I _ c u⟩
    have hpt : (-(h' : ℂ) / (c : ℂ) - (u : ℂ)) + Complex.I = (τ₀ : ℂ) + ((-q₂ : ℤ) : ℂ) := by
      have hq₂C : (h' : ℂ) - ((((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℂ) =
          (c : ℂ) * (q₂ : ℂ) := by exact_mod_cast hq₂
      simp only [τ₀, Int.cast_neg]
      field_simp [hcC]
      linear_combination -hq₂C
    have hEq :
        (⟨(-(h' : ℂ) / (c : ℂ) - (u : ℂ)) + Complex.I, im_neg_div_sub_add_I h' c u⟩ : ℍ) =
          ⟨(τ₀ : ℂ) + ((-q₂ : ℤ) : ℂ), by simpa using τ₀.im_pos⟩ := UpperHalfPlane.ext hpt
    rw [hEq]
    exact faberFun_add_int d (-q₂) τ₀
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (c : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (((v : ZMod c).val : ℤ) : ℂ) /
          (c : ℂ)) := by
    have hhC : (h : ℂ) = (((v : ZMod c).val : ℕ) : ℂ) + (c : ℂ) * (q₁ : ℂ) := by
      have h1 : (h : ℂ) - (((v : ZMod c).val : ℤ) : ℂ) = (c : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
      simp only [Int.cast_natCast] at h1
      linear_combination h1
    have hdiff :
        -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (h : ℂ) / (c : ℂ) =
          -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (((v : ZMod c).val : ℤ) : ℂ) / (c : ℂ) +
            ((-(n * q₁ : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hhC, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      field_simp [hcC]
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [fordUnitIntegrand, fordArcIntegrand, hfun, hexp]

private lemma faberPrimitive_sub_fordTangencyPoint (d n : ℕ) {h₁ h h₂ : ℤ} {c₁ c c₂ : ℕ}
    (hc₁ : 1 ≤ c₁) (hc : 1 ≤ c) (hc₂ : 1 ≤ c₂)
    (hdet1 : h * (c₁ : ℤ) - h₁ * (c : ℤ) = 1)
    (hdet2 : h₂ * (c : ℤ) - h * (c₂ : ℤ) = 1) :
    faberPrimitive d n
        (ModularGroup.fordTangencyPoint h (c : ℤ) h₂ (c₂ : ℤ)
          (Int.natCast_pos.mpr hc) (Int.natCast_pos.mpr hc₂) : ℂ) -
      faberPrimitive d n
        (ModularGroup.fordTangencyPoint h₁ (c₁ : ℤ) h (c : ℤ)
          (Int.natCast_pos.mpr hc₁) (Int.natCast_pos.mpr hc) : ℂ) =
      ∫ u in (-(c₁ : ℝ) / (c : ℝ))..((c₂ : ℝ) / (c : ℝ)),
        fordArcIntegrand d n c h (c₁ : ℤ) u := by
  have hdet : h * (c₁ : ℤ) - (c : ℤ) * h₁ = 1 := by linarith
  have hderiv : ∀ u ∈ Set.uIcc (-(c₁ : ℝ) / (c : ℝ)) ((c₂ : ℝ) / (c : ℝ)),
      HasDerivAt (fun t : ℝ ↦ faberPrimitive d n (fordArc h c hc t : ℂ))
        (fordArcIntegrand d n c h (c₁ : ℤ) u) u := by
    intro u _
    have hP := hasDerivAt_faberPrimitive d n (fordArc h c hc u).im_pos
    have hcomp := hP.comp u (hasDerivAt_coe_fordArc h hc u)
    refine hcomp.congr_deriv ?_
    simp only [faberIntegrand, UpperHalfPlane.ofComplex_apply_of_im_pos (fordArc h c hc u).im_pos]
    have hinv : faberFun d (fordArc h c hc u) =
        faberFun d ⟨(-((c₁ : ℤ) : ℂ) / (c : ℂ) - (u : ℂ)) + Complex.I,
          im_neg_div_sub_add_I (c₁ : ℤ) c u⟩ := by
      rw [← faberFun_smul d (fordSL2Z h (c : ℤ) (c₁ : ℤ) h₁ hdet),
        fordSL2Z_smul_fordArc hc hdet u]
    have hexp :
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (fordArc h c hc u : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (c : ℂ)) *
            Complex.exp ((2 * Real.pi * (n : ℝ) : ℂ) /
              ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [fordArc]
      have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1u : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      push_cast
      field_simp [hcC, h1u]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hinv, hexp, fordArcIntegrand]
    ring
  rw [← fordArc_eq_fordTangencyPoint_right hc hc₂ hdet2,
    ← fordArc_eq_fordTangencyPoint_left hc₁ hc hdet1,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_fordArcIntegrand d n hc h (c₁ : ℤ)).intervalIntegrable _ _)]

/-! ### 4. Farey–Ford Dissection Identity -/

/-- The unique representative of a residue class $a \in \mathbb{Z}/c\mathbb{Z}$ lying in the
Farey neighbor denominator window $[N - c + 1, N]$ (for $1 \le c \le N$). -/
def uniqueLiftIcc (N c : ℕ) (a : ZMod c) : ℕ :=
  N - (((N : ℤ) - (a.val : ℤ)) % (c : ℤ)).toNat

theorem uniqueLiftIcc_mem_Icc {N c : ℕ} (hc : 1 ≤ c) (hcN : c ≤ N) (a : ZMod c) :
    uniqueLiftIcc N c a ∈ Finset.Icc (N - c + 1) N := by
  have hcZ : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.mpr hc
  have hmod_nn : 0 ≤ ((N : ℤ) - (a.val : ℤ)) % (c : ℤ) := Int.emod_nonneg _ hcZ.ne'
  have hmod_lt : ((N : ℤ) - (a.val : ℤ)) % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos _ hcZ
  have hto_lt : (((N : ℤ) - (a.val : ℤ)) % (c : ℤ)).toNat < c := by omega
  simp only [uniqueLiftIcc, Finset.mem_Icc]
  omega

theorem uniqueLiftIcc_cast_zmod {N c : ℕ} [NeZero c] (hcN : c ≤ N) (a : ZMod c) :
    ((uniqueLiftIcc N c a : ℕ) : ZMod c) = a := by
  have hc : 1 ≤ c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcZ : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.mpr hc
  have hmod_nn : 0 ≤ ((N : ℤ) - (a.val : ℤ)) % (c : ℤ) := Int.emod_nonneg _ hcZ.ne'
  have hmod_lt : ((N : ℤ) - (a.val : ℤ)) % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos _ hcZ
  have hto_le : (((N : ℤ) - (a.val : ℤ)) % (c : ℤ)).toNat ≤ N := by omega
  have hZ : ((uniqueLiftIcc N c a : ℕ) : ℤ) ≡ (a.val : ℤ) [ZMOD (c : ℤ)] := by
    rw [uniqueLiftIcc, Nat.cast_sub hto_le, Int.toNat_of_nonneg hmod_nn, Int.modEq_iff_dvd]
    refine ⟨-(((N : ℤ) - (a.val : ℤ)) / (c : ℤ)), ?_⟩
    have hdiv := Int.mul_ediv_add_emod ((N : ℤ) - (a.val : ℤ)) (c : ℤ)
    linarith
  have hZ' : (((uniqueLiftIcc N c a : ℕ) : ℤ) : ZMod c) = ((a.val : ℤ) : ZMod c) :=
    (ZMod.intCast_eq_intCast_iff _ _ c).mpr hZ
  simpa [ZMod.natCast_zmod_val] using hZ'

theorem eq_uniqueLiftIcc_of_mem_Icc {N c x : ℕ} [NeZero c] (hcN : c ≤ N) {a : ZMod c}
    (hx : x ∈ Finset.Icc (N - c + 1) N) (hcast : (x : ZMod c) = a) :
    x = uniqueLiftIcc N c a := by
  have hc : 1 ≤ c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hy := uniqueLiftIcc_mem_Icc hc hcN a
  have hcast' : ((uniqueLiftIcc N c a : ℕ) : ZMod c) = a := uniqueLiftIcc_cast_zmod hcN a
  have hmod : (x : ℤ) ≡ ((uniqueLiftIcc N c a : ℕ) : ℤ) [ZMOD (c : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simp [hcast, hcast']
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
  rw [Finset.mem_Icc] at hx hy
  have hlow_x : (N : ℤ) - (c : ℤ) + 1 ≤ (x : ℤ) := by omega
  have hhi_x : (x : ℤ) ≤ (N : ℤ) := by omega
  have hlow_y : (N : ℤ) - (c : ℤ) + 1 ≤ (uniqueLiftIcc N c a : ℤ) := by omega
  have hhi_y : (uniqueLiftIcc N c a : ℤ) ≤ (N : ℤ) := by omega
  have hcZ : (1 : ℤ) ≤ (c : ℤ) := by omega
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private def fareyUnitMap (N : ℕ) (k : ℕ) : Σ c : ℕ, (ZMod (c + 1))ˣ :=
  let r := Rat.fareyElem N (k + 1)
  ⟨r.den - 1, ZMod.unitOfCoprime r.num.natAbs (by rw [Nat.sub_add_cancel r.pos]; exact r.reduced)⟩

private lemma fareyUnitMap_mem {N : ℕ} (hN : 1 ≤ N)
    {k : ℕ} (hk : k ∈ Finset.range (Rat.fareyCard N)) :
    fareyUnitMap N k ∈ (Finset.range N).sigma (fun c ↦ (Finset.univ : Finset (ZMod (c + 1))ˣ)) := by
  rw [Finset.mem_range] at hk
  have hden_pos : 1 ≤ (Rat.fareyElem N (k + 1)).den := (Rat.fareyElem N (k + 1)).pos
  have hden_le : (Rat.fareyElem N (k + 1)).den ≤ N :=
    Rat.fareyElem_den_le hN (Nat.succ_le_of_lt hk)
  refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
  dsimp [fareyUnitMap]
  omega

private lemma fareyUnitMap_injOn {N : ℕ} (hN : 1 ≤ N) :
    Set.InjOn (fareyUnitMap N) (Finset.range (Rat.fareyCard N)) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  set r₁ := Rat.fareyElem N (k₁ + 1)
  set r₂ := Rat.fareyElem N (k₂ + 1)
  have hk₁_le : k₁ + 1 ≤ Rat.fareyCard N := Nat.succ_le_of_lt hk₁
  have hk₂_le : k₂ + 1 ≤ Rat.fareyCard N := Nat.succ_le_of_lt hk₂
  have hr₁_pos : 0 < r₁ := by
    rw [← Rat.fareyElem_zero N]
    exact Rat.strictMonoOn_fareyElem hN (Set.mem_Iic.mpr (Nat.zero_le _))
      (Set.mem_Iic.mpr hk₁_le) (Nat.succ_pos k₁)
  have hr₂_pos : 0 < r₂ := by
    rw [← Rat.fareyElem_zero N]
    exact Rat.strictMonoOn_fareyElem hN (Set.mem_Iic.mpr (Nat.zero_le _))
      (Set.mem_Iic.mpr hk₂_le) (Nat.succ_pos k₂)
  have hr₁_le : r₁ ≤ 1 := Rat.fareyElem_le_one N (k₁ + 1)
  have hr₂_le : r₂ ≤ 1 := Rat.fareyElem_le_one N (k₂ + 1)
  have hden_sub : r₁.den - 1 = r₂.den - 1 := congrArg Sigma.fst heq
  have hden_eq : r₁.den = r₂.den := by
    have h1 := r₁.pos; have h2 := r₂.pos; omega
  have hnum1_pos : 1 ≤ r₁.num := by have := Rat.num_pos.mpr hr₁_pos; omega
  have hnum2_pos : 1 ≤ r₂.num := by have := Rat.num_pos.mpr hr₂_pos; omega
  have hnum1_le : r₁.num ≤ (r₁.den : ℤ) := by simpa using (Rat.le_iff r₁ 1).mp hr₁_le
  have hnum2_le : r₂.num ≤ (r₂.den : ℤ) := by simpa using (Rat.le_iff r₂ 1).mp hr₂_le
  have hnum_eq : r₁.num = r₂.num := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt r₁.pos) with h1 | hgt1
    · have h2 : r₂.den = 1 := hden_eq ▸ h1.symm
      omega
    · have hlt1 : r₁.num.natAbs < r₁.den - 1 + 1 := by
        rw [Nat.sub_add_cancel r₁.pos]
        by_contra hge
        have heq1 : r₁.num.natAbs = r₁.den := by omega
        have hcop := r₁.reduced
        rw [heq1, Nat.coprime_self] at hcop
        omega
      have hlt2 : r₂.num.natAbs < r₂.den - 1 + 1 := by
        rw [Nat.sub_add_cancel r₂.pos]
        by_contra hge
        have heq2 : r₂.num.natAbs = r₂.den := by omega
        have hcop := r₂.reduced
        rw [heq2, Nat.coprime_self] at hcop
        omega
      have hcast : ∀ (c₁ c₂ : ℕ) (hc : c₁ = c₂) (u₁ : (ZMod (c₁ + 1))ˣ) (u₂ : (ZMod (c₂ + 1))ˣ),
          HEq u₁ u₂ → (u₁ : ZMod (c₁ + 1)).val = (u₂ : ZMod (c₂ + 1)).val := by
        intro c₁ c₂ hc u₁ u₂ h; subst hc; cases h; rfl
      have hval := hcast (r₁.den - 1) (r₂.den - 1) hden_sub
        (ZMod.unitOfCoprime r₁.num.natAbs (by rw [Nat.sub_add_cancel r₁.pos]; exact r₁.reduced))
        (ZMod.unitOfCoprime r₂.num.natAbs (by rw [Nat.sub_add_cancel r₂.pos]; exact r₂.reduced))
        (Sigma.ext_iff.mp heq).2
      simp only [ZMod.coe_unitOfCoprime] at hval
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      omega
  have hr_eq : r₁ = r₂ := Rat.ext hnum_eq hden_eq
  have hidx : k₁ + 1 = k₂ + 1 :=
    (Rat.strictMonoOn_fareyElem hN).injOn
      (Set.mem_Iic.mpr hk₁_le) (Set.mem_Iic.mpr hk₂_le) hr_eq
  omega

private lemma fareyUnitMap_surjOn {N : ℕ} (hN : 1 ≤ N) :
    Set.SurjOn (fareyUnitMap N) (Finset.range (Rat.fareyCard N))
      ((Finset.range N).sigma fun c ↦ (Finset.univ : Finset (ZMod (c + 1))ˣ)) := by
  have hcard :
      ((Finset.range N).sigma fun c ↦ (Finset.univ : Finset (ZMod (c + 1))ˣ)).card ≤
        (Finset.range (Rat.fareyCard N)).card := by
    rw [Finset.card_range, Finset.card_sigma, Rat.fareyCard_eq_sum_totient]
    refine le_of_eq ?_
    refine Finset.sum_nbij (fun c ↦ c + 1)
      (fun c hc ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos c, Nat.succ_le_of_lt (Finset.mem_range.mp hc)⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun c hc ↦ ⟨c - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr
        (by have := Finset.mem_Icc.mp (Finset.mem_coe.mp hc); omega)),
        by have := Finset.mem_Icc.mp (Finset.mem_coe.mp hc); dsimp; omega⟩)
      (fun c _ ↦ by simp [ZMod.card_units_eq_totient])
  intro p hp
  obtain ⟨k, hk, hkp⟩ := Finset.surj_on_of_inj_on_of_card_le (fun k _ ↦ fareyUnitMap N k)
    (fun k hk ↦ fareyUnitMap_mem hN hk)
    (fun k₁ k₂ hk₁ hk₂ h ↦ fareyUnitMap_injOn hN hk₁ hk₂ h) hcard p hp
  exact ⟨k, hk, hkp.symm⟩

private noncomputable def fareyTangency (N k : ℕ) : ℍ :=
  if k < Rat.fareyCard N then
    ModularGroup.fordTangencyPoint
      (Rat.fareyElem N k).num ((Rat.fareyElem N k).den : ℤ)
      (Rat.fareyElem N (k + 1)).num ((Rat.fareyElem N (k + 1)).den : ℤ)
      (Int.natCast_pos.mpr (Rat.fareyElem N k).pos)
      (Int.natCast_pos.mpr (Rat.fareyElem N (k + 1)).pos)
  else
    let ξ₀ := ModularGroup.fordTangencyPoint
      (Rat.fareyElem N 0).num ((Rat.fareyElem N 0).den : ℤ)
      (Rat.fareyElem N 1).num ((Rat.fareyElem N 1).den : ℤ)
      (Int.natCast_pos.mpr (Rat.fareyElem N 0).pos)
      (Int.natCast_pos.mpr (Rat.fareyElem N 1).pos)
    ⟨(ξ₀ : ℂ) + 1, by simpa using ξ₀.im_pos⟩

private lemma fareyTangency_term_eq (d n : ℕ) {N k : ℕ} (hN : 1 ≤ N) (hk : k < Rat.fareyCard N) :
    faberPrimitive d n (fareyTangency N (k + 1) : ℂ) -
        faberPrimitive d n (fareyTangency N k : ℂ) =
      ∫ u in (-(uniqueLiftIcc N ((fareyUnitMap N k).1 + 1) ↑(fareyUnitMap N k).2⁻¹ : ℝ) /
            (((fareyUnitMap N k).1 + 1 : ℕ) : ℝ))..
          ((uniqueLiftIcc N ((fareyUnitMap N k).1 + 1) (-↑(fareyUnitMap N k).2⁻¹) : ℝ) /
            (((fareyUnitMap N k).1 + 1 : ℕ) : ℝ)),
        fordUnitIntegrand d n ((fareyUnitMap N k).1 + 1) (fareyUnitMap N k).2 u := by
  set r₀ := Rat.fareyElem N k
  set r₁ := Rat.fareyElem N (k + 1)
  have hcons01 : Rat.IsConsecutiveFarey N r₀ r₁ :=
    Rat.isConsecutiveFarey_iff_exists_fareyElem.mpr ⟨k, hk, rfl, rfl⟩
  have hdet01 : r₁.num * (r₀.den : ℤ) - r₀.num * (r₁.den : ℤ) = 1 := by
    simpa [Int.areFareyNeighbors_iff, Rat.reducedPair_fst, Rat.reducedPair_snd] using
      hcons01.areFareyNeighbors_reducedPair
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (Rat.fareyElem_nonneg N k) hcons01.lt
  have hnum1_eq : (r₁.num.natAbs : ℤ) = r₁.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hr₁_pos).le
  set c₁ : ℕ := r₁.den - 1
  have hc1_succ : c₁ + 1 = r₁.den := Nat.sub_add_cancel r₁.pos
  have hc1_le : c₁ + 1 ≤ N := hc1_succ.symm ▸ Rat.fareyElem_den_le hN (Nat.succ_le_of_lt hk)
  let v : (ZMod (c₁ + 1))ˣ :=
    ZMod.unitOfCoprime r₁.num.natAbs (by rw [hc1_succ]; exact r₁.reduced)
  have hc0_mem : r₀.den ∈ Finset.Icc (N - (c₁ + 1) + 1) N := by
    have hle := (Rat.mem_fareyFinset.mp hcons01.left_mem).2
    have hgt := hcons01.lt_add_den
    exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  have hc0_cast : (r₀.den : ZMod (c₁ + 1)) = ↑v⁻¹ := by
    have hmul1 : (v : ZMod (c₁ + 1)) * (r₀.den : ZMod (c₁ + 1)) = 1 := by
      simp only [v, ZMod.coe_unitOfCoprime]
      have hmod : (r₁.num.natAbs : ℤ) * (r₀.den : ℤ) ≡ 1 [ZMOD ((c₁ + 1 : ℕ) : ℤ)] := by
        rw [hnum1_eq, hc1_succ, Int.modEq_iff_dvd]; exact ⟨-r₀.num, by linarith⟩
      simpa using (ZMod.intCast_eq_intCast_iff _ _ (c₁ + 1)).mpr hmod
    calc (r₀.den : ZMod (c₁ + 1))
        = (↑v⁻¹ : ZMod (c₁ + 1)) * ((v : ZMod (c₁ + 1)) * (r₀.den : ZMod (c₁ + 1))) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑v⁻¹ := by rw [hmul1, mul_one]
  have hc0_eq : r₀.den = uniqueLiftIcc N (c₁ + 1) ↑v⁻¹ :=
    eq_uniqueLiftIcc_of_mem_Icc hc1_le hc0_mem hc0_cast
  have hh_cast : (r₁.num : ZMod (c₁ + 1)) = (v : ZMod (c₁ + 1)) := by
    rw [← hnum1_eq, Int.cast_natCast]; simp [v]
  have hξk : fareyTangency N k =
      ModularGroup.fordTangencyPoint r₀.num (r₀.den : ℤ) r₁.num (r₁.den : ℤ)
        (Int.natCast_pos.mpr r₀.pos) (Int.natCast_pos.mpr r₁.pos) := by
    simp only [fareyTangency, ite_eq_left hk]; rfl
  have hφ_eq : fareyUnitMap N k = ⟨c₁, v⟩ := rfl
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
  · set r₂ := Rat.fareyElem N (k + 2)
    have hcons12 : Rat.IsConsecutiveFarey N r₁ r₂ :=
      Rat.isConsecutiveFarey_iff_exists_fareyElem.mpr ⟨k + 1, hk1, rfl, rfl⟩
    have hdet12 : r₂.num * (r₁.den : ℤ) - r₁.num * (r₂.den : ℤ) = 1 := by
      simpa [Int.areFareyNeighbors_iff, Rat.reducedPair_fst, Rat.reducedPair_snd] using
        hcons12.areFareyNeighbors_reducedPair
    have hc2_mem : r₂.den ∈ Finset.Icc (N - (c₁ + 1) + 1) N := by
      have hle := (Rat.mem_fareyFinset.mp hcons12.right_mem).2
      have hgt := hcons12.lt_add_den
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    have hc2_cast : (r₂.den : ZMod (c₁ + 1)) = -↑v⁻¹ := by
      have hmul1 : (v : ZMod (c₁ + 1)) * (r₂.den : ZMod (c₁ + 1)) = -1 := by
        simp only [v, ZMod.coe_unitOfCoprime]
        have hmod : (r₁.num.natAbs : ℤ) * (r₂.den : ℤ) ≡ -1 [ZMOD ((c₁ + 1 : ℕ) : ℤ)] := by
          rw [hnum1_eq, hc1_succ, Int.modEq_iff_dvd]; exact ⟨-r₂.num, by linarith⟩
        simpa using (ZMod.intCast_eq_intCast_iff _ _ (c₁ + 1)).mpr hmod
      calc (r₂.den : ZMod (c₁ + 1))
          = (↑v⁻¹ : ZMod (c₁ + 1)) * ((v : ZMod (c₁ + 1)) * (r₂.den : ZMod (c₁ + 1))) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = -↑v⁻¹ := by rw [hmul1, mul_neg, mul_one]
    have hc2_eq : r₂.den = uniqueLiftIcc N (c₁ + 1) (-↑v⁻¹) :=
      eq_uniqueLiftIcc_of_mem_Icc hc1_le hc2_mem hc2_cast
    have hξk1 : fareyTangency N (k + 1) =
        ModularGroup.fordTangencyPoint r₁.num (r₁.den : ℤ) r₂.num (r₂.den : ℤ)
          (Int.natCast_pos.mpr r₁.pos) (Int.natCast_pos.mpr r₂.pos) := by
      simp only [fareyTangency, ite_eq_left hk1]; rfl
    rw [hξk, hξk1, faberPrimitive_sub_fordTangencyPoint d n r₀.pos r₁.pos r₂.pos hdet01 hdet12,
      hφ_eq]
    dsimp only
    rw [← hc0_eq, ← hc2_eq]
    conv_lhs => rw [← hc1_succ]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    exact fordArcIntegrand_eq_fordUnitIntegrand d n hh_cast (by simpa using hc0_cast) u
  · have hr₁_one : r₁ = 1 := by
      rw [show r₁ = Rat.fareyElem N (Rat.fareyCard N) from by rw [← hk1]]
      exact Rat.fareyElem_fareyCard hN
    have hr₁_num : r₁.num = 1 := by simp [hr₁_one]
    have hr₁_den : r₁.den = 1 := by simp [hr₁_one]
    have hdet12 : ((N + 1 : ℕ) : ℤ) * (r₁.den : ℤ) - r₁.num * (N : ℤ) = 1 := by
      rw [hr₁_num, hr₁_den]; push_cast; ring
    have hc2_mem : N ∈ Finset.Icc (N - (c₁ + 1) + 1) N :=
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hc2_cast : (N : ZMod (c₁ + 1)) = -↑v⁻¹ := by
      have hc0 : c₁ = 0 := by omega
      have hsub : Subsingleton (ZMod (c₁ + 1)) := by
        rw [hc0]; exact inferInstanceAs (Subsingleton (ZMod 1))
      exact Subsingleton.elim _ _
    have hc2_eq : N = uniqueLiftIcc N (c₁ + 1) (-↑v⁻¹) :=
      eq_uniqueLiftIcc_of_mem_Icc hc1_le hc2_mem hc2_cast
    have hξM_eq : (fareyTangency N (k + 1) : ℂ) =
        (ModularGroup.fordTangencyPoint r₁.num (r₁.den : ℤ) ((N + 1 : ℕ) : ℤ) (N : ℤ)
          (Int.natCast_pos.mpr r₁.pos) (Int.natCast_pos.mpr hN) : ℂ) := by
      have h0 : Rat.fareyElem N 0 = 0 := Rat.fareyElem_zero N
      have h1 : Rat.fareyElem N 1 = 1 / (N : ℚ) := Rat.fareyElem_one hN
      have h1_num : (1 / (N : ℚ)).num = 1 := by
        rw [one_div, Rat.inv_natCast_num_of_pos hN]
      have h1_den : (1 / (N : ℚ)).den = N := by
        rw [one_div, Rat.inv_natCast_den_of_pos hN]
      have hnotlt : ¬(k + 1 < Rat.fareyCard N) := by omega
      simp only [fareyTangency, ite_eq_right hnotlt, ModularGroup.coe_fordTangencyPoint,
        h0, h1, Rat.num_zero, Rat.den_zero, h1_num, h1_den, hr₁_num, hr₁_den]
      have hden_ne : (1 : ℂ) + (N : ℂ) ^ 2 ≠ 0 := by
        have hpos : (0 : ℝ) < 1 + (N : ℝ) ^ 2 := by positivity
        exact_mod_cast hpos.ne'
      push_cast
      field_simp [hden_ne]
      ring
    rw [hξk, hξM_eq, faberPrimitive_sub_fordTangencyPoint d n r₀.pos r₁.pos hN hdet01 hdet12,
      hφ_eq]
    dsimp only
    rw [← hc0_eq, ← hc2_eq]
    conv_lhs => rw [← hc1_succ]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    exact fordArcIntegrand_eq_fordUnitIntegrand d n hh_cast (by simpa using hc0_cast) u

/-- **Farey–Ford dissection identity**: for every $d \ge 1$, $n \ge 1$, and Farey order $N \ge 1$,
the $n$-th Fourier coefficient of $\Phi_d(j(\tau))$ equals the exact sum of Ford-circle arc
integrals over all $1 \le c \le N$ and $v \in (\mathbb{Z}/c\mathbb{Z})^\times$. -/
theorem faberCoeff_eq_sum_farey_ford {d n N : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (UpperHalfPlane.laurentQExpansion 1 (faberFun d)).coeff (n : ℤ) =
      ∑ c ∈ Finset.range N, ∑ v : (ZMod (c + 1))ˣ,
        ∫ u in (-(uniqueLiftIcc N (c + 1) ↑v⁻¹ : ℝ) / ((c + 1 : ℕ) : ℝ))..
            ((uniqueLiftIcc N (c + 1) (-↑v⁻¹) : ℝ) / ((c + 1 : ℕ) : ℝ)),
          fordUnitIntegrand d n (c + 1) v u := by
  have hM : 1 ≤ Rat.fareyCard N := Rat.fareyCard_pos hN
  have htel :
      (UpperHalfPlane.laurentQExpansion 1 (faberFun d)).coeff (n : ℤ) =
        ∑ k ∈ Finset.range (Rat.fareyCard N),
          (faberPrimitive d n (fareyTangency N (k + 1) : ℂ) -
            faberPrimitive d n (fareyTangency N k : ℂ)) := by
    rw [Finset.sum_range_sub (fun k ↦ faberPrimitive d n (fareyTangency N k : ℂ)) (Rat.fareyCard N)]
    have hξ0 : fareyTangency N 0 =
        ModularGroup.fordTangencyPoint
          (Rat.fareyElem N 0).num ((Rat.fareyElem N 0).den : ℤ)
          (Rat.fareyElem N 1).num ((Rat.fareyElem N 1).den : ℤ)
          (Int.natCast_pos.mpr (Rat.fareyElem N 0).pos)
          (Int.natCast_pos.mpr (Rat.fareyElem N 1).pos) := by
      have hM0 : 0 < Rat.fareyCard N := hM
      simp only [fareyTangency, ite_eq_left hM0]
    have hξM : (fareyTangency N (Rat.fareyCard N) : ℂ) = (fareyTangency N 0 : ℂ) + 1 := by
      rw [hξ0]
      simp only [fareyTangency, ite_eq_right (lt_irrefl (Rat.fareyCard N))]
    rw [hξM, faberPrimitive_add_one_sub hd hn (fareyTangency N 0)]
  let G : (Σ c : ℕ, (ZMod (c + 1))ˣ) → ℂ := fun p ↦
    ∫ u in (-(uniqueLiftIcc N (p.1 + 1) ↑p.2⁻¹ : ℝ) / ((p.1 + 1 : ℕ) : ℝ))..
        ((uniqueLiftIcc N (p.1 + 1) (-↑p.2⁻¹) : ℝ) / ((p.1 + 1 : ℕ) : ℝ)),
      fordUnitIntegrand d n (p.1 + 1) p.2 u
  have hS :
      (∑ c ∈ Finset.range N, ∑ v : (ZMod (c + 1))ˣ, G ⟨c, v⟩) =
        ∑ p ∈ (Finset.range N).sigma (fun c ↦ (Finset.univ : Finset (ZMod (c + 1))ˣ)), G p :=
    (Finset.sum_sigma _ _ G).symm
  rw [htel, hS]
  exact Finset.sum_nbij (fareyUnitMap N) (fun k hk ↦ fareyUnitMap_mem hN hk)
    (fareyUnitMap_injOn hN) (fareyUnitMap_surjOn hN)
    fun k hk ↦ fareyTangency_term_eq d n hN (Finset.mem_range.mp hk)

end TauCeti
