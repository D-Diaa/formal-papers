module

public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import PaperLib.Probability.Malliavin.IsonormalChaos.SymmetricTensor
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Multiple Wiener–Itô Integrals and Wiener Chaos Subspaces for Isonormal Processes

This module develops coordinate-free multiple Wiener–Itô integration `I_q` and Wiener chaos
subspaces on `σ(W)` for an arbitrary isonormal Gaussian process `W : H →ₗ[ℝ] (Ω → ℝ)` on an
arbitrary real inner product space `H`:

1. **Joint Gaussian laws**: `ProbabilityTheory.IsIsonormalProcess.hasLaw_pi_of_orthonormal` for
   finite orthonormal families.
2. **Multiple Wiener–Itô integral `I_q`**: `ProbabilityTheory.isonormalMultipleIntegral` extends
   `symTensorDiag q h ↦ [‖h‖^q H_q(W(‖h‖⁻¹ • h))]_{L²(P)}` as a continuous linear operator
   `SymHilbertTensorPow H q →L[ℝ] Lp ℝ 2 P` satisfying
   `⟨I_q(f), I_m(g)⟩_{L²} = δ_{q,m} q! ⟨f, g⟩_{H^{\odot q}}`.
3. **Wiener chaos subspaces and projections**: `ProbabilityTheory.isonormalSigma`, closed
   `ProbabilityTheory.isonormalChaosSubmodule`, orthogonal projections
   `ProbabilityTheory.isonormalChaosProj`, and pairwise orthogonality
   `ProbabilityTheory.isOrtho_isonormalChaosSubmodule`.

## Main declarations

* `ProbabilityTheory.IsIsonormalProcess.hasLaw_pi_of_orthonormal`.
* `ProbabilityTheory.isonormalMultipleIntegral`,
  `ProbabilityTheory.coeFn_isonormalMultipleIntegral_symTensorDiag`,
  `ProbabilityTheory.isonormalMultipleIntegral_zero_symTensorDiag`,
  `ProbabilityTheory.isonormalMultipleIntegral_one_symTensorDiag`,
  `ProbabilityTheory.norm_isonormalMultipleIntegral`,
  `ProbabilityTheory.inner_isonormalMultipleIntegral`,
  `ProbabilityTheory.inner_isonormalMultipleIntegral_of_ne`.
* `ProbabilityTheory.isonormalSigma`, `ProbabilityTheory.comap_le_isonormalSigma`,
  `ProbabilityTheory.isonormalSigma_le_iff`, `ProbabilityTheory.isonormalSigma_le`,
  `ProbabilityTheory.isonormalChaosSubmodule`,
  `ProbabilityTheory.isonormalChaosSubmodule_def`,
  `ProbabilityTheory.mem_isonormalChaosSubmodule_iff`,
  `ProbabilityTheory.isClosed_isonormalChaosSubmodule`,
  `ProbabilityTheory.isonormalChaosProj`,
  `ProbabilityTheory.isonormalChaosProj_mem`,
  `ProbabilityTheory.inner_sub_isonormalChaosProj_eq_zero`,
  `ProbabilityTheory.isOrtho_isonormalChaosSubmodule`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Finite-Dimensional Joint Gaussian Laws and Unconditional Hermite Pairing -/

section JointLaws

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

private lemma isonormal_hasLaw_pair (hW : IsIsonormalProcess W P) {h₁ h₂ : H}
    (hh₁ : ‖h₁‖ = 1) (hh₂ : ‖h₂‖ = 1) :
    HasLaw (fun ω ↦ (W h₁ ω, W h₂ ω))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          (p.1, inner ℝ h₁ h₂ * p.1 + Real.sqrt (1 - inner ℝ h₁ h₂ ^ 2) * p.2))) P := by
  have := hW.isProbabilityMeasure
  set ρ : ℝ := inner ℝ h₁ h₂
  have hρ_abs : |ρ| ≤ 1 := by
    calc |inner ℝ h₁ h₂| ≤ ‖h₁‖ * ‖h₂‖ := abs_real_inner_le_norm h₁ h₂
      _ = 1 := by rw [hh₁, hh₂, mul_one]
  have hρ2 : ρ ^ 2 ≤ 1 := by
    have hpow : |ρ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ρ) hρ_abs; rwa [sq_abs] at hpow
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ2 : ρ ^ 2 + σ ^ 2 = 1 := by dsimp only [σ]; linarith [Real.sq_sqrt (sub_nonneg.mpr hρ2)]
  have hmeas_pair : Measurable (fun ω ↦ (W h₁ ω, W h₂ ω)) :=
    (hW.measurable h₁).prodMk (hW.measurable h₂)
  refine ⟨hmeas_pair.aemeasurable, ?_⟩
  apply Measure.ext_of_charFunDual; ext L
  rw [charFunDual_apply, integral_map hmeas_pair.aemeasurable (by fun_prop),
    charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
  set t₁ : ℝ := L (1, 0); set t₂ : ℝ := L (0, 1)
  have hL_eq : ∀ a b : ℝ, L (a, b) = t₁ * a + t₂ * b := fun a b ↦ by
    have hab : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b]
  have hlhs : (fun ω : Ω ↦ Complex.exp (↑(L (W h₁ ω, W h₂ ω)) * Complex.I)) =
      fun ω : Ω ↦ Complex.exp (↑(W (t₁ • h₁ + t₂ • h₂) ω) * Complex.I) := by
    ext ω; rw [hL_eq, map_add, map_smul, map_smul]; simp
  have hchar : (∫ ω : Ω, Complex.exp (↑(W (t₁ • h₁ + t₂ • h₂) ω) * Complex.I) ∂P) =
      charFun (gaussianReal 0 (‖t₁ • h₁ + t₂ • h₂‖₊ ^ 2)) 1 := by
    rw [← (hW.hasLaw (t₁ • h₁ + t₂ • h₂)).map_eq, charFun_apply_real,
      integral_map (hW.measurable _).aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_one, one_mul]
  rw [hlhs, hchar, charFun_gaussianReal]
  have hrhs : (fun p : ℝ × ℝ ↦ Complex.exp (↑(L (p.1, ρ * p.1 + σ * p.2)) * Complex.I)) =
      fun p : ℝ × ℝ ↦
        Complex.exp (↑(t₁ + t₂ * ρ) * ↑p.1 * Complex.I) *
          Complex.exp (↑(t₂ * σ) * ↑p.2 * Complex.I) := by
    ext p; rw [hL_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hrhs, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (fun u : ℝ ↦ Complex.exp (↑(t₁ + t₂ * ρ) * ↑u * Complex.I))
    (fun v : ℝ ↦ Complex.exp (↑(t₂ * σ) * ↑v * Complex.I)),
    ← charFun_apply_real, ← charFun_apply_real,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have hnorm : ‖t₁ • h₁ + t₂ • h₂‖ ^ 2 = (t₁ + t₂ * ρ) ^ 2 + (t₂ * σ) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hh₁, hh₂, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      show inner ℝ h₁ h₂ = ρ from rfl]
    linear_combination -t₂ ^ 2 * hσ2
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, one_pow, mul_one,
    NNReal.coe_one, Complex.ofReal_one, NNReal.coe_pow, coe_nnNorm]
  rw [hnorm]; push_cast; ring

private lemma isonormal_integral_hermite_mul_hermite (hW : IsIsonormalProcess W P)
    {h₁ h₂ : H} (hh₁ : ‖h₁‖ = 1) (hh₂ : ‖h₂‖ = 1) (m n : ℕ) :
    ∫ ω, aeval (W h₁ ω) (hermite m) * aeval (W h₂ ω) (hermite n) ∂P =
      if m = n then (n.factorial : ℝ) * inner ℝ h₁ h₂ ^ n else 0 :=
  hW.integral_hermite_mul_hermite_of_hasLaw hh₁ hh₂ (isonormal_hasLaw_pair hW hh₁ hh₂) m n

/-- Finite orthonormal families `(e i)_{i ∈ κ}` under an isonormal Gaussian process have
independent standard normal coordinates `HasLaw (fun ω i ↦ W (e i) ω) γ[κ] P`. -/
theorem IsIsonormalProcess.hasLaw_pi_of_orthonormal (hW : IsIsonormalProcess W P)
    {κ : Type*} [Fintype κ] {e : κ → H} (he : Orthonormal ℝ e) :
    HasLaw (fun ω i ↦ W (e i) ω) γ[κ] P := by
  classical
  have := hW.isProbabilityMeasure
  have hmeas : Measurable (fun ω (i : κ) ↦ W (e i) ω) :=
    measurable_pi_iff.mpr fun i ↦ hW.measurable (e i)
  refine ⟨hmeas.aemeasurable, ?_⟩
  apply Measure.ext_of_charFunDual; ext L
  let c : κ → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq : ∀ x : κ → ℝ, L x = ∑ i : κ, c i * x i := fun x ↦ by
    have hx : x = ∑ i : κ, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let h : H := ∑ i : κ, c i • e i
  have hlhs_fn : (fun ω : Ω ↦ Complex.exp (↑(L (fun i ↦ W (e i) ω)) * Complex.I)) =
      fun ω : Ω ↦ Complex.exp (↑(W h ω) * Complex.I) := by
    ext ω; rw [hL_eq]; simp [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hlhs : charFunDual (P.map fun ω i ↦ W (e i) ω) L =
      charFun (gaussianReal 0 (‖h‖₊ ^ 2)) 1 := by
    rw [charFunDual_apply, integral_map hmeas.aemeasurable (by fun_prop), hlhs_fn,
      ← (hW.hasLaw h).map_eq, charFun_apply_real,
      integral_map (hW.measurable h).aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_one, one_mul]
  let c_lp : EuclideanSpace ℝ κ := WithLp.toLp 2 c
  have hrhs_fn : (fun x : κ → ℝ ↦ Complex.exp (↑(L x) * Complex.I)) =
      fun x : κ → ℝ ↦ Complex.exp (↑(piGaussianLinearObservable κ c_lp x) * Complex.I) := by
    ext x; rw [hL_eq]; rfl
  have hrhs : charFunDual γ[κ] L = charFun (gaussianReal 0 (‖c_lp‖₊ ^ 2)) 1 := by
    rw [charFunDual_apply, hrhs_fn,
      ← ((isIsonormalProcess_pi_gaussianReal κ).hasLaw c_lp).map_eq, charFun_apply_real,
      integral_map ((isIsonormalProcess_pi_gaussianReal κ).measurable c_lp).aemeasurable
        (by fun_prop)]
    simp only [Complex.ofReal_one, one_mul]
  have hnorm_sq : ‖h‖ ^ 2 = ‖c_lp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, show h = ∑ i : κ, c i • e i from rfl, sum_inner]
    have hinner : ∑ i : κ, inner ℝ (c i • e i) (∑ j : κ, c j • e j) = ∑ i : κ, c i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp he i i,
          ite_eq_left rfl, mul_one, sq]
      · intro j _ hji
        rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp he i j,
          ite_eq_right hji.symm, mul_zero, mul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hinner, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [c_lp, sq_abs]
  have hnn_eq : ‖h‖₊ ^ 2 = ‖c_lp‖₊ ^ 2 := by
    apply NNReal.coe_injective
    simpa [NNReal.coe_pow, coe_nnNorm] using hnorm_sq
  rw [hlhs, hrhs, hnn_eq]

end JointLaws

/-! ### 2. Multiple Wiener–Itô Integral `I_q` on `SymHilbertTensorPow` -/

section MultipleIntegral

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

private def isonormalDiagFun (W : H →ₗ[ℝ] (Ω → ℝ)) (q : ℕ) (h : H) (ω : Ω) : ℝ :=
  ‖h‖ ^ q * aeval (W (‖h‖⁻¹ • h) ω) (hermite q)

private lemma memLp_two_isonormalDiagFun (hW : IsIsonormalProcess W P) (q : ℕ) (h : H) :
    MemLp (isonormalDiagFun W q h) 2 P := by
  have := hW.isProbabilityMeasure
  by_cases hh : h = 0
  · subst hh
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have h0 : isonormalDiagFun W 0 0 = fun _ ↦ 1 := funext fun _ ↦ by simp [isonormalDiagFun]
      rw [h0]; exact memLp_const (1 : ℝ)
    · have h0 : isonormalDiagFun W q 0 = fun _ ↦ 0 := funext fun ω ↦ by
        simp [isonormalDiagFun, zero_pow hq.ne']
      rw [h0]; exact memLp_const (0 : ℝ)
  · have hnrm : ‖‖h‖⁻¹ • h‖ = 1 := norm_smul_inv_norm hh
    have hnn : ‖‖h‖⁻¹ • h‖₊ = 1 := NNReal.coe_injective (by simpa using hnrm)
    have hlaw : HasLaw (W (‖h‖⁻¹ • h)) (gaussianReal 0 1) P := by
      have h' := hW.hasLaw (‖h‖⁻¹ • h); rwa [hnn, one_pow] at h'
    let P_pol : ℝ[X] := Polynomial.C (‖h‖ ^ q) * ((hermite q).map (algebraMap ℤ ℝ))
    have hP_eq : isonormalDiagFun W q h = fun ω ↦ P_pol.eval (W (‖h‖⁻¹ • h) ω) := funext fun ω ↦ by
      simp only [P_pol, isonormalDiagFun, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_map_algebraMap]
    rw [hP_eq]
    exact hlaw.memLp_fun_comp (TauCeti.memLp_two_eval_gaussianReal 0 1 P_pol)

private lemma integral_isonormalDiagFun_mul (hW : IsIsonormalProcess W P) (m n : ℕ)
    (h₁ h₂ : H) :
    ∫ ω, isonormalDiagFun W m h₁ ω * isonormalDiagFun W n h₂ ω ∂P =
      if m = n then (m.factorial : ℝ) * (inner ℝ h₁ h₂) ^ m else 0 := by
  have := hW.isProbabilityMeasure
  by_cases hh₁ : h₁ = 0
  · subst hh₁
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · by_cases hh₂ : h₂ = 0
      · subst hh₂
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [isonormalDiagFun]
        · simp [isonormalDiagFun, Nat.ne_of_lt hn, zero_pow hn.ne']
      · have hnrm₂ : ‖‖h₂‖⁻¹ • h₂‖ = 1 := norm_smul_inv_norm hh₂
        have hm0 : isonormalDiagFun W 0 0 = fun _ ↦ 1 := funext fun _ ↦ by simp [isonormalDiagFun]
        rw [hm0]; simp only [one_mul, isonormalDiagFun, integral_const_mul]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hint : ∫ ω, aeval (W (‖h₂‖⁻¹ • h₂) ω) (hermite n) ∂P = 0 := by
            have := isonormal_integral_hermite_mul_hermite hW hnrm₂ hnrm₂ 0 n
            simpa [Nat.ne_of_lt hn] using this
          rw [hint, mul_zero, ite_eq_right (Nat.ne_of_lt hn)]
    · have h0 : isonormalDiagFun W m 0 = fun _ ↦ 0 := funext fun _ ↦ by
        simp [isonormalDiagFun, zero_pow hm.ne']
      rw [h0]; simp only [zero_mul, integral_zero, inner_zero_left]
      split_ifs with hmn
      · simp [zero_pow hm.ne']
      · rfl
  · by_cases hh₂ : h₂ = 0
    · subst hh₂
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hnrm₁ : ‖‖h₁‖⁻¹ • h₁‖ = 1 := norm_smul_inv_norm hh₁
        have hn0 : isonormalDiagFun W 0 0 = fun _ ↦ 1 := funext fun _ ↦ by simp [isonormalDiagFun]
        rw [hn0]; simp only [mul_one, isonormalDiagFun, integral_const_mul]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        · have hint : ∫ ω, aeval (W (‖h₁‖⁻¹ • h₁) ω) (hermite m) ∂P = 0 := by
            have := isonormal_integral_hermite_mul_hermite hW hnrm₁ hnrm₁ 0 m
            simpa [Nat.ne_of_lt hm] using this
          rw [hint, mul_zero, ite_eq_right (Nat.ne_of_gt hm)]
      · have h0 : isonormalDiagFun W n 0 = fun _ ↦ 0 := funext fun _ ↦ by
          simp [isonormalDiagFun, zero_pow hn.ne']
        rw [h0]; simp only [mul_zero, integral_zero, inner_zero_right]
        split_ifs with hmn
        · subst hmn; simp [zero_pow hn.ne']
        · rfl
    · have hnrm₁ : ‖‖h₁‖⁻¹ • h₁‖ = 1 := norm_smul_inv_norm hh₁
      have hnrm₂ : ‖‖h₂‖⁻¹ • h₂‖ = 1 := norm_smul_inv_norm hh₂
      have heq : (fun ω ↦ isonormalDiagFun W m h₁ ω * isonormalDiagFun W n h₂ ω) =
          fun ω ↦ (‖h₁‖ ^ m * ‖h₂‖ ^ n) *
            (aeval (W (‖h₁‖⁻¹ • h₁) ω) (hermite m) * aeval (W (‖h₂‖⁻¹ • h₂) ω) (hermite n)) := by
        ext ω; simp only [isonormalDiagFun]; ring
      rw [heq, integral_const_mul, isonormal_integral_hermite_mul_hermite hW hnrm₁ hnrm₂ m n]
      split_ifs with hmn
      · subst hmn
        have hin : inner ℝ (‖h₁‖⁻¹ • h₁) (‖h₂‖⁻¹ • h₂) = ‖h₁‖⁻¹ * ‖h₂‖⁻¹ * inner ℝ h₁ h₂ := by
          rw [real_inner_smul_left, real_inner_smul_right]; ring
        rw [hin, mul_pow, mul_pow]
        have hn₁ : ‖h₁‖ ≠ 0 := norm_ne_zero_iff.mpr hh₁
        have hn₂ : ‖h₂‖ ≠ 0 := norm_ne_zero_iff.mpr hh₂
        have hcancel : (‖h₁‖ ^ m * ‖h₂‖ ^ m) * (‖h₁‖⁻¹ ^ m * ‖h₂‖⁻¹ ^ m) = 1 := by
          calc (‖h₁‖ ^ m * ‖h₂‖ ^ m) * (‖h₁‖⁻¹ ^ m * ‖h₂‖⁻¹ ^ m)
              = (‖h₁‖ * ‖h₁‖⁻¹) ^ m * (‖h₂‖ * ‖h₂‖⁻¹) ^ m := by
                rw [mul_pow, mul_pow]; ring
            _ = 1 := by rw [mul_inv_cancel₀ hn₁, mul_inv_cancel₀ hn₂, one_pow, mul_one]
        calc (‖h₁‖ ^ m * ‖h₂‖ ^ m) *
              ((m.factorial : ℝ) * ((‖h₁‖⁻¹ ^ m * ‖h₂‖⁻¹ ^ m) * inner ℝ h₁ h₂ ^ m))
            = (m.factorial : ℝ) * ((‖h₁‖ ^ m * ‖h₂‖ ^ m) * (‖h₁‖⁻¹ ^ m * ‖h₂‖⁻¹ ^ m)) *
                inner ℝ h₁ h₂ ^ m := by ring
          _ = (m.factorial : ℝ) * inner ℝ h₁ h₂ ^ m := by rw [hcancel, mul_one]
      · rw [mul_zero]

private def isonormalDiagElem (hW : IsIsonormalProcess W P) (q : ℕ) (h : H) : Lp ℝ 2 P :=
  (memLp_two_isonormalDiagFun hW q h).toLp (isonormalDiagFun W q h)

private lemma inner_isonormalDiagElem (hW : IsIsonormalProcess W P) (m n : ℕ) (h₁ h₂ : H) :
    inner ℝ (isonormalDiagElem hW m h₁) (isonormalDiagElem hW n h₂) =
      if m = n then (m.factorial : ℝ) * (inner ℝ h₁ h₂) ^ m else 0 := by
  rw [L2.inner_def]
  have hae : (fun ω ↦ inner ℝ ((isonormalDiagElem hW m h₁) ω) ((isonormalDiagElem hW n h₂) ω)) =ᵐ[P]
      fun ω ↦ isonormalDiagFun W m h₁ ω * isonormalDiagFun W n h₂ ω := by
    filter_upwards [(memLp_two_isonormalDiagFun hW m h₁).coeFn_toLp,
      (memLp_two_isonormalDiagFun hW n h₂).coeFn_toLp] with ω hω₁ hω₂
    rw [RCLike.inner_apply, conj_trivial]
    change (isonormalDiagElem hW n h₂) ω * (isonormalDiagElem hW m h₁) ω = _
    dsimp only [isonormalDiagElem] at *
    rw [hω₁, hω₂, mul_comm]
  rw [integral_congr_ae hae, integral_isonormalDiagFun_mul hW m n h₁ h₂]

private lemma norm_linComb_isonormalDiagElem_sq (hW : IsIsonormalProcess W P) (q : ℕ)
    (c : H →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (isonormalDiagElem hW q) c‖ ^ 2 =
      (q.factorial : ℝ) * ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [sum_inner, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
  rw [inner_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_isonormalDiagElem hW q q, ite_eq_left rfl, inner_symTensorDiag]
  ring

private lemma denseRange_linComb_symTensorDiag (q : ℕ) :
    DenseRange (Finsupp.linearCombination ℝ (symTensorDiag q : H → SymHilbertTensorPow H q)) := by
  rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination,
    Submodule.dense_iff_topologicalClosure_eq_top]
  exact dense_span_symTensorDiag

/-- The **multiple Wiener–Itô integral** `I_q : SymHilbertTensorPow H q →L[ℝ] Lp ℝ 2 P`
associated with an isonormal Gaussian process `W : H →ₗ[ℝ] (Ω → ℝ)` on `(Ω, P)`, normalized so
that `I_q(h^{\otimes q}) = ‖h‖^q H_q(W(‖h‖⁻¹ • h))` and `‖I_q(f)‖_{L²(P)} = √(q!) ‖f‖`. -/
def isonormalMultipleIntegral (hW : IsIsonormalProcess W P) (q : ℕ) :
    SymHilbertTensorPow H q →L[ℝ] Lp ℝ 2 P :=
  (Finsupp.linearCombination ℝ (isonormalDiagElem hW q)).extendOfNorm
    (Finsupp.linearCombination ℝ (symTensorDiag q))

private lemma isonormalMultipleIntegral_symTensorDiag_eq (hW : IsIsonormalProcess W P)
    (q : ℕ) (h : H) :
    isonormalMultipleIntegral hW q (symTensorDiag q h) = isonormalDiagElem hW q h := by
  have hnorm : ∃ C : ℝ, ∀ c : H →₀ ℝ,
      ‖Finsupp.linearCombination ℝ (isonormalDiagElem hW q) c‖ ≤
        C * ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ := by
    refine ⟨Real.sqrt (q.factorial : ℝ), fun c ↦ ?_⟩
    have hsq : ‖Finsupp.linearCombination ℝ (isonormalDiagElem hW q) c‖ ^ 2 ≤
        (Real.sqrt (q.factorial : ℝ) * ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), norm_linComb_isonormalDiagElem_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hext := LinearMap.extendOfNorm_eq (denseRange_linComb_symTensorDiag (H := H) q) hnorm
    (Finsupp.single h (1 : ℝ))
  rw [isonormalMultipleIntegral]; simpa using hext

/-- Almost-everywhere evaluation of `isonormalMultipleIntegral hW q (symTensorDiag q h)`. -/
theorem coeFn_isonormalMultipleIntegral_symTensorDiag (hW : IsIsonormalProcess W P) (q : ℕ)
    (h : H) :
    ⇑(isonormalMultipleIntegral hW q (symTensorDiag q h)) =ᵐ[P]
      fun ω ↦ ‖h‖ ^ q * aeval (W (‖h‖⁻¹ • h) ω) (hermite q) := by
  rw [isonormalMultipleIntegral_symTensorDiag_eq]
  exact (memLp_two_isonormalDiagFun hW q h).coeFn_toLp

/-- At `q = 0`, `isonormalMultipleIntegral hW 0 (symTensorDiag 0 h)` is the constant `1` in
`L²(P)`. -/
@[simp]
theorem isonormalMultipleIntegral_zero_symTensorDiag (hW : IsIsonormalProcess W P)
    [IsFiniteMeasure P] (h : H) :
    isonormalMultipleIntegral hW 0 (symTensorDiag 0 h) = Lp.const 2 P (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [coeFn_isonormalMultipleIntegral_symTensorDiag hW 0 h,
    Lp.coeFn_const 2 P (1 : ℝ)] with ω h₁ h₂
  rw [h₁, h₂]
  simp

/-- At `q = 1`, `isonormalMultipleIntegral hW 1 (symTensorDiag 1 h)` equals `hW.toL2Isometry h`. -/
@[simp]
theorem isonormalMultipleIntegral_one_symTensorDiag (hW : IsIsonormalProcess W P) (h : H) :
    isonormalMultipleIntegral hW 1 (symTensorDiag 1 h) = hW.toL2Isometry h := by
  have := hW.isProbabilityMeasure
  apply Lp.ext
  filter_upwards [coeFn_isonormalMultipleIntegral_symTensorDiag hW 1 h,
    hW.coeFn_toL2Isometry h] with ω h₁ h₂
  rw [h₁, h₂]
  by_cases hh : h = 0
  · subst hh; simp
  · have hm : W (‖h‖⁻¹ • h) ω = ‖h‖⁻¹ * W h ω := by rw [W.map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [pow_one, hermite_one, aeval_X, hm]
    rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh), one_mul]

/-- `L²(P)` norm scaling of the multiple Wiener–Itô integral:
`‖isonormalMultipleIntegral hW q f‖ = √(q!) * ‖f‖`. -/
theorem norm_isonormalMultipleIntegral (hW : IsIsonormalProcess W P) (q : ℕ)
    (f : SymHilbertTensorPow H q) :
    ‖isonormalMultipleIntegral hW q f‖ = Real.sqrt (q.factorial : ℝ) * ‖f‖ := by
  have heq : ∀ c : H →₀ ℝ,
      ‖isonormalMultipleIntegral hW q (Finsupp.linearCombination ℝ (symTensorDiag q) c)‖ =
        Real.sqrt (q.factorial : ℝ) * ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ := by
    intro c
    have hmap : isonormalMultipleIntegral hW q (Finsupp.linearCombination ℝ (symTensorDiag q) c) =
        Finsupp.linearCombination ℝ (isonormalDiagElem hW q) c := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum,
        isonormalMultipleIntegral_symTensorDiag_eq]
    rw [hmap]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), norm_linComb_isonormalDiagElem_sq]
  exact (denseRange_linComb_symTensorDiag (H := H) q).induction_on f
    (isClosed_eq (isonormalMultipleIntegral hW q).continuous.norm
      (continuous_const.mul continuous_norm)) heq

/-- Orthogonality of multiple Wiener–Itô integrals of different orders `m ≠ n`. -/
theorem inner_isonormalMultipleIntegral_of_ne (hW : IsIsonormalProcess W P) {m n : ℕ}
    (hmn : m ≠ n) (f : SymHilbertTensorPow H m) (g : SymHilbertTensorPow H n) :
    inner ℝ (isonormalMultipleIntegral hW m f) (isonormalMultipleIntegral hW n g) = 0 := by
  have hdiag : ∀ h₁ h₂ : H,
      inner ℝ (isonormalMultipleIntegral hW m (symTensorDiag m h₁))
        (isonormalMultipleIntegral hW n (symTensorDiag n h₂)) = 0 := by
    intro h₁ h₂
    simp only [isonormalMultipleIntegral_symTensorDiag_eq]
    rw [inner_isonormalDiagElem, ite_eq_right hmn]
  have hleft : ∀ h₁ : H,
      inner ℝ (isonormalMultipleIntegral hW m (symTensorDiag m h₁))
        (isonormalMultipleIntegral hW n g) = 0 := by
    intro h₁
    let L : SymHilbertTensorPow H n →L[ℝ] ℝ :=
      (innerSL ℝ (isonormalMultipleIntegral hW m (symTensorDiag m h₁))).comp
        (isonormalMultipleIntegral hW n)
    have hL0 : L = 0 := by
      refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
        dense_span_symTensorDiag) ?_
      rintro _ ⟨h₂, rfl⟩; exact hdiag h₁ h₂
    exact DFunLike.congr_fun hL0 g
  let L' : SymHilbertTensorPow H m →L[ℝ] ℝ :=
    ((innerSL ℝ : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P →L[ℝ] ℝ).flip (isonormalMultipleIntegral hW n g)).comp
      (isonormalMultipleIntegral hW m)
  have hL'0 : L' = 0 := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      dense_span_symTensorDiag) ?_
    rintro _ ⟨h₁, rfl⟩; exact hleft h₁
  exact DFunLike.congr_fun hL'0 f

/-- Isometry-scaled inner product for multiple Wiener–Itô integrals of equal order `q`:
`inner ℝ (I_q f) (I_q g) = (q!) * inner ℝ f g`. -/
theorem inner_isonormalMultipleIntegral (hW : IsIsonormalProcess W P) (q : ℕ)
    (f g : SymHilbertTensorPow H q) :
    inner ℝ (isonormalMultipleIntegral hW q f) (isonormalMultipleIntegral hW q g) =
      (q.factorial : ℝ) * inner ℝ f g := by
  have h1 := norm_isonormalMultipleIntegral hW q (f + g)
  have h2 := norm_isonormalMultipleIntegral hW q (f - g)
  rw [map_add] at h1; rw [map_sub] at h2
  have hsq1 : ‖isonormalMultipleIntegral hW q f + isonormalMultipleIntegral hW q g‖ ^ 2 =
      (q.factorial : ℝ) * ‖f + g‖ ^ 2 := by
    rw [h1, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsq2 : ‖isonormalMultipleIntegral hW q f - isonormalMultipleIntegral hW q g‖ ^ 2 =
      (q.factorial : ℝ) * ‖f - g‖ ^ 2 := by
    rw [h2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [norm_add_sq_real, norm_add_sq_real] at hsq1
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq2
  rw [norm_isonormalMultipleIntegral, norm_isonormalMultipleIntegral, mul_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)] at hsq1 hsq2
  linarith

end MultipleIntegral

/-! ### 3. Generated `σ`-Field, Wiener Chaos Subspaces, and Orthogonal Projections -/

section ChaosSubspaces

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sub-`σ`-field `σ(W) = ⨆ h : H, σ(W h)` generated by a linear family `W : H →ₗ[ℝ] (Ω → ℝ)`. -/
@[instance_reducible]
def isonormalSigma (W : H →ₗ[ℝ] (Ω → ℝ)) : MeasurableSpace Ω :=
  ⨆ h : H, MeasurableSpace.comap (W h) inferInstance

/-- Every coordinate `W h` is `isonormalSigma W`-measurable. -/
theorem comap_le_isonormalSigma (W : H →ₗ[ℝ] (Ω → ℝ)) (h : H) :
    MeasurableSpace.comap (W h) inferInstance ≤ isonormalSigma W :=
  le_iSup (fun h' : H ↦ MeasurableSpace.comap (W h') inferInstance) h

/-- Characterization of `σ`-algebras containing `isonormalSigma W`. -/
theorem isonormalSigma_le_iff {W : H →ₗ[ℝ] (Ω → ℝ)} {m : MeasurableSpace Ω} :
    isonormalSigma W ≤ m ↔ ∀ h : H, MeasurableSpace.comap (W h) inferInstance ≤ m :=
  iSup_le_iff

section WithMeasurableSpace

variable [MeasurableSpace Ω]

/-- `isonormalSigma W` is contained in the ambient `σ`-algebra whenever `W` is an isonormal
process. -/
theorem isonormalSigma_le {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P) :
    isonormalSigma W ≤ ‹MeasurableSpace Ω› :=
  isonormalSigma_le_iff.mpr fun h ↦ measurable_iff_comap_le.mp (hW.measurable h)

variable {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

/-- The `q`-th Wiener chaos subspace `ℋ_q = ran(I_q) ≤ Lp ℝ 2 P`. -/
def isonormalChaosSubmodule (hW : IsIsonormalProcess W P) (q : ℕ) : Submodule ℝ (Lp ℝ 2 P) :=
  LinearMap.range (isonormalMultipleIntegral hW q).toLinearMap

/-- Definitional characterization of `isonormalChaosSubmodule`. -/
theorem isonormalChaosSubmodule_def (hW : IsIsonormalProcess W P) (q : ℕ) :
    isonormalChaosSubmodule hW q =
      LinearMap.range (isonormalMultipleIntegral hW q).toLinearMap := by
  rfl

/-- Membership criterion for `isonormalChaosSubmodule hW q`. -/
@[simp]
theorem mem_isonormalChaosSubmodule_iff {hW : IsIsonormalProcess W P} {q : ℕ} {x : Lp ℝ 2 P} :
    x ∈ isonormalChaosSubmodule hW q ↔ ∃ f : SymHilbertTensorPow H q,
      isonormalMultipleIntegral hW q f = x := by
  rw [isonormalChaosSubmodule]
  exact LinearMap.mem_range

/-- Each Wiener chaos subspace `isonormalChaosSubmodule hW q` is closed in `Lp ℝ 2 P`. -/
theorem isClosed_isonormalChaosSubmodule (hW : IsIsonormalProcess W P) (q : ℕ) :
    IsClosed (isonormalChaosSubmodule hW q : Set (Lp ℝ 2 P)) := by
  have hc_pos : 0 < Real.sqrt (q.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos q))
  have : CompleteSpace (SymHilbertTensorPow H q) :=
    isClosed_symHilbertTensorSubmodule.completeSpace_coe
  let I_iso : SymHilbertTensorPow H q →ₗᵢ[ℝ] Lp ℝ 2 P :=
    { toLinearMap := (Real.sqrt (q.factorial : ℝ))⁻¹ • (isonormalMultipleIntegral hW q).toLinearMap
      norm_map' := fun f ↦ by
        simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), norm_isonormalMultipleIntegral]
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] }
  have hrange : Set.range I_iso = (isonormalChaosSubmodule hW q : Set (Lp ℝ 2 P)) := by
    ext x; simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range, isonormalChaosSubmodule]
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨(Real.sqrt (q.factorial : ℝ))⁻¹ • f, ?_⟩
      change (isonormalMultipleIntegral hW q) ((Real.sqrt (q.factorial : ℝ))⁻¹ • f) = I_iso f
      rw [map_smul]; rfl
    · rintro ⟨f, rfl⟩
      refine ⟨Real.sqrt (q.factorial : ℝ) • f, ?_⟩
      change (Real.sqrt (q.factorial : ℝ))⁻¹ •
          isonormalMultipleIntegral hW q (Real.sqrt (q.factorial : ℝ) • f) = _
      rw [map_smul, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]; rfl
  rw [← hrange]
  exact I_iso.isometry.isClosedEmbedding.isClosed_range

/-- Orthogonal projection `J_q : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P` onto the `q`-th Wiener chaos
subspace `isonormalChaosSubmodule hW q`. -/
def isonormalChaosProj (hW : IsIsonormalProcess W P) (q : ℕ) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  let _ : CompleteSpace (isonormalChaosSubmodule hW q) :=
    (isClosed_isonormalChaosSubmodule hW q).completeSpace_coe
  (isonormalChaosSubmodule hW q).starProjection

/-- Every value of `isonormalChaosProj hW q F` belongs to `isonormalChaosSubmodule hW q`. -/
theorem isonormalChaosProj_mem (hW : IsIsonormalProcess W P) (q : ℕ) (F : Lp ℝ 2 P) :
    isonormalChaosProj hW q F ∈ isonormalChaosSubmodule hW q := by
  let _ : CompleteSpace (isonormalChaosSubmodule hW q) :=
    (isClosed_isonormalChaosSubmodule hW q).completeSpace_coe
  exact Submodule.starProjection_apply_mem (isonormalChaosSubmodule hW q) F

/-- The projection residual `F - isonormalChaosProj hW q F` is orthogonal to every element of
`isonormalChaosSubmodule hW q`. -/
theorem inner_sub_isonormalChaosProj_eq_zero (hW : IsIsonormalProcess W P) (q : ℕ)
    (F y : Lp ℝ 2 P) (hy : y ∈ isonormalChaosSubmodule hW q) :
    inner ℝ (F - isonormalChaosProj hW q F) y = 0 := by
  let _ : CompleteSpace (isonormalChaosSubmodule hW q) :=
    (isClosed_isonormalChaosSubmodule hW q).completeSpace_coe
  exact Submodule.starProjection_inner_eq_zero F y hy

/-- Distinct Wiener chaos subspaces `isonormalChaosSubmodule hW m` and
`isonormalChaosSubmodule hW n` (`m ≠ n`) are mutually orthogonal in `Lp ℝ 2 P`. -/
theorem isOrtho_isonormalChaosSubmodule (hW : IsIsonormalProcess W P) {m n : ℕ} (hmn : m ≠ n) :
    (isonormalChaosSubmodule hW m) ⟂ (isonormalChaosSubmodule hW n) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro x ⟨f, rfl⟩ y ⟨g, rfl⟩
  exact inner_isonormalMultipleIntegral_of_ne hW hmn f g

end WithMeasurableSpace

end ChaosSubspaces

end ProbabilityTheory
