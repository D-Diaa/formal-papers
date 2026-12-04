/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ConvexityBound
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.WeissZfr
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P2.HeckeFiniteL

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.StripBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Section B.6.1 Theorems for Ray Class and Finite-Order Hecke Characters

This helper module discharges all Section B.6.1 Part 2 results unconditionally in Lean with
standard axioms for every number field `K : Type` and every finite-order Hecke character
`χ : HeckeCharacter K` (equivalently, every ray class character `η : RayClassCharacter 𝔪`):

1. **Zero-free region and strip convexity input** (`exists_convexity_bound_primitiveRayClass`,
   `exists_classical_zeroFreeProfile_primitiveRayClass`):
   Discharges the `HeckeTateSpec` hypothesis from `RayClassAnalytic.rayClassLFunctionData` to
   invoke `WeissZfr.weiss_zero_free_region_and_band_counts` and
   `ConvexityBound.hecke_strip_convexity_of_tate`.
2. **Theorem B.6.1.3 for ray class characters** (`norm_logDeriv_heckeLFunctionC_le_log_sq`):
   Applies `norm_logDeriv_le_log_sq_of_zeroFreeProfile` to obtain
   `‖logDeriv (heckeLFunctionC ψ.character) s‖ ≤ C * (Real.log |s.im|) ^ 2`
   uniformly in the classical zero-free region `1 - α * η(|s.im|) ≤ s.re` for large `|s.im|`.
3. **Corollary B.6.1.5 (Logarithmic derivative on the 1-line)**
   (`isBigO_logDeriv_heckeLFunctionC_one_line`):
   `(fun t : ℝ ↦ logDeriv (heckeLFunctionC ψ.character) (1 + t * I)) =O[cocompact ℝ]
     (fun t : ℝ ↦ (Real.log |t|) ^ 2)`.
4. **Theorem B.6.1.6 (Polynomial growth of reciprocals on the 1-line)**
   (`exists_isBigO_inv_heckeLFunctionC_one_line`):
   Follows equations (B.6.1.22)–(B.6.1.33) via the strip derivative bound, the 3-4-1 inequality
   `1 ≤ ‖ζ_K(σ)^3 * L_f(σ + it, χ)^4 * L_f(σ + 2it, χ^2)‖`, and horizontal FTC
   (`inv_norm_le_of_threeFourOne_and_deriv_bound`).
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain Metric NumberField Set Topology
open scoped BigOperators NumberField Real

namespace TauCeti.LFunctions

open PaperLib.LSeries TauCeti.GlobalNumberFields

/-! ### 1. Discharging `HeckeTateSpec` from `RayClassAnalytic.rayClassLFunctionData` -/

private theorem rayClassLFunctionData_heckeTateSpec (K : Type) [Field K] [NumberField K]
    (χ : PrimitiveRayClassCharacter K) :
    ∃ d : AnalyticLFunctionData,
      d.degree = Module.finrank ℚ K ∧
      (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
      d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
      (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧
      (∀ ν ∈ d.gammaC, ν = 0) ∧
      (χ.character ≠ 1 → d.polarOrder = 0) ∧
      (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
      d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
      d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
      (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
      (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s) := by
  refine ⟨rayClassLFunctionData χ, rayClassLFunctionData_degree χ,
    rayClassLFunctionData_conductor χ, rayClassLFunctionData_coeff χ, ?_, ?_,
    fun hne ↦ by simp [(primitive_character_eq_one_iff χ).not.mp hne],
    fun heq ↦ by simp [(primitive_character_eq_one_iff χ).mp heq],
    rayClassLFunctionData_hasDirichletAgreement χ,
    rayClassLFunctionData_hasMeromorphicContinuation χ,
    rayClassLFunctionData_hasFunctionalEquation χ,
    rayClassLFunctionData_isFiniteOrder χ,
    fun hne ↦ differentiable_rayClassLFunctionData_lFunction hne,
    fun heq s hs ↦ ?_⟩
  · intro μ hμ
    rw [rayClassLFunctionData_gammaR, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_replicate] at hμ
    rcases hμ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro ν hν
    rw [rayClassLFunctionData_gammaC, Multiset.mem_replicate] at hν
    exact hν.2
  · have h1 : χ = 1 := (primitive_character_eq_one_iff χ).mp heq
    subst h1
    exact analyticAt_rayClassLFunctionData_lFunction_one hs

/-- For the trivial primitive ray class character `1`,
`heckeLFunctionC 1.character = dedekindZetaC K`. -/
private theorem heckeLFunctionC_primitive_one_eq {K : Type} [Field K] [NumberField K] :
    heckeLFunctionC (1 : PrimitiveRayClassCharacter K).character = dedekindZetaC K := by
  rw [PrimitiveRayClassCharacter.character_one, heckeLFunctionC_def, dedekindZetaC_def,
    RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1; funext s; exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm

/-- Helper: `{x : ℝ | R ≤ |x|}` lies in `cocompact ℝ` for any `R : ℝ`. -/
private theorem eventually_le_abs_cocompact (R : ℝ) : ∀ᶠ x : ℝ in cocompact ℝ, R ≤ |x| := by
  rw [Filter.eventually_iff, Filter.mem_cocompact]
  refine ⟨Metric.closedBall (0 : ℝ) R, isCompact_closedBall 0 R, fun x hx ↦ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    not_le] at hx
  exact hx.le

/-- **Polynomial convexity bound on `Re s ≥ 1 / 2` away from `s = 1`** for any primitive ray
class character `ψ : PrimitiveRayClassCharacter K`. -/
theorem exists_convexity_bound_primitiveRayClass {K : Type} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) :
    ∃ C_conv > (0 : ℝ), ∀ s : ℂ, 1 / 2 ≤ s.re → 1 ≤ |s.im| →
      ‖heckeLFunctionC ψ.character s‖ ≤ C_conv * |s.im| ^ (Module.finrank ℚ K : ℝ) := by
  obtain ⟨C₁, hC₁, hdir⟩ := norm_LSeries_unitary_le_exp_finrank
  obtain ⟨d, hspec⟩ := rayClassLFunctionData_heckeTateSpec K ψ
  obtain ⟨hEq, _, hConv⟩ := hecke_strip_convexity_of_tate hspec hC₁ (fun w _ hs ↦ hdir K w hs)
  set n : ℕ := Module.finrank ℚ K
  set C₀ : ℝ := 7 * ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (3 * Real.exp C₁) ^ n * (6 : ℝ) ^ n
  have hQpos : (0 : ℝ) < (d.conductor : ℕ) := Nat.cast_pos.mpr d.conductor.pos
  refine ⟨C₀, by positivity, fun s hre him ↦ ?_⟩
  have h1 := hConv s hre (Or.inr him)
  rw [hEq] at h1
  have h6 : |s.im| + 5 ≤ 6 * |s.im| := by linarith
  have hpow : (|s.im| + 5) ^ n ≤ (6 : ℝ) ^ n * |s.im| ^ (n : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h6 n
  calc ‖heckeLFunctionC ψ.character s‖
      ≤ 7 * ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (3 * Real.exp C₁) ^ n * (|s.im| + 5) ^ n := h1
    _ ≤ 7 * ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (3 * Real.exp C₁) ^ n *
          ((6 : ℝ) ^ n * |s.im| ^ (n : ℝ)) := by gcongr
    _ = C₀ * |s.im| ^ (n : ℝ) := by dsimp only [C₀]; ring

/-- **Classical zero-free region for a primitive ray class character `ψ`** (Proposition B.6.1.1
extracted from `WeissZfr.weiss_zero_free_region_and_band_counts`): for `|s.im| ≥ 2` (avoiding any
possible real Siegel zero), there exist `A > 0`, `B ≥ 1` with `A / log (3 * B) ≤ 1 / 2` such that
`heckeLFunctionC ψ.character s ≠ 0` whenever `1 - A / log (B * (|s.im| + 3)) < s.re` and
`2 ≤ |s.im|`. -/
theorem exists_classical_zeroFreeProfile_primitiveRayClass {K : Type} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) :
    ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧ A / Real.log (3 * B) ≤ 1 / 2 ∧
      ∀ s : ℂ, 1 - A / Real.log (B * (|s.im| + 3)) < s.re → 2 ≤ |s.im| →
        heckeLFunctionC ψ.character s ≠ 0 := by
  obtain ⟨_, c_ZFR, _, hc_ZFR, hZFR⟩ :=
    weiss_zero_free_region_and_band_counts rayClassLFunctionData_heckeTateSpec
  obtain ⟨_, _, _, _, exc, _, hnoZero⟩ := hZFR K ψ.conductor
  set n : ℕ := Module.finrank ℚ K
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
  set Qm : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm ψ.conductor.finitePart * n ^ n
  have hQm1 : 1 ≤ Qm := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
    (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp ψ.conductor.finitePart_ne_zero)))
    (Nat.one_le_pow _ _ hn_pos)
  set B : ℝ := (Qm : ℝ)
  have hB1 : 1 ≤ B := Nat.one_le_cast.mpr hQm1
  set A : ℝ := min (c_ZFR / (n : ℝ)) (Real.log (3 * B) / 2)
  have hlog3B : 1 ≤ Real.log (3 * B) := by
    have h1 : Real.exp 1 ≤ 3 * B := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hA_pos : 0 < A := lt_min (div_pos hc_ZFR (by positivity)) (by linarith)
  have hsmall : A / Real.log (3 * B) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    calc A ≤ Real.log (3 * B) / 2 := min_le_right _ _
      _ = 1 / 2 * Real.log (3 * B) := by ring
  refine ⟨A, B, hA_pos, hB1, hsmall, fun s hre him hzero ↦ ?_⟩
  have hs_ne0_im : s.im ≠ 0 := by intro h; rw [h, abs_zero] at him; linarith
  have hs_gt0 : 0 < s.re := by
    have hlog_ge : Real.log (3 * B) ≤ Real.log (B * (|s.im| + 3)) :=
      Real.log_le_log (by positivity) (by nlinarith [abs_nonneg s.im])
    have hle_half : A / Real.log (B * (|s.im| + 3)) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_left hA_pos.le (by linarith) hlog_ge).trans hsmall
    linarith
  have hs_lt1 : s.re < 1 := by
    by_contra hge
    push Not at hge
    by_cases h1 : ψ.character = 1
    · have hψ1 : ψ = 1 := (primitive_character_eq_one_iff ψ).mp h1
      subst hψ1
      rw [heckeLFunctionC_primitive_one_eq] at hzero
      rcases lt_or_eq_of_le hge with hgt | heq
      · rw [dedekindZetaC_eq_dedekindZeta hgt,
          TauCeti.dedekindZeta_eq_LSeries_normCoeff_one] at hzero
        have hsum := (TauCeti.summable_idealTerm_one_iff (K := K) (s := s)).mpr hgt
        have hne := (1 : TauCeti.MultiplicativeIdealWeight K).LSeries_ne_zero_of_summable_idealTerm
          (by simpa [TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_one] using hsum)
        rw [TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_one] at hne
        exact hne hzero
      · have hs1 : s ≠ 1 := fun h ↦ hs_ne0_im (by simp [h])
        exact TauCeti.ne_zero_of_eqOn_dedekindZeta (K := K) heq.symm hs1
          (analyticOnNhd_dedekindZetaC_compl_one s hs1).differentiableAt
          (fun z hz ↦ dedekindZetaC_eq_dedekindZeta hz) hzero
    · have hχ_def : HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character ≠ 1 := by
        simpa using h1
      have hshift : (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character).shift = 0 :=
        HeckeCharacter.shift_ofRayClassCharacter ψ.character
      have hnt : ∀ t : ℝ, HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character ≠
          HeckeCharacter.normPow K (Complex.I * t) := by
        intro t ht
        have hfin := HeckeCharacter.isFiniteOrder_ofRayClassCharacter ψ.character
        rw [ht] at hfin
        obtain ⟨m, hm_pos, hm_pow⟩ := (HeckeCharacter.isFiniteOrder_iff _).mp hfin
        have ht0 : t = 0 := by
          by_contra ht_ne
          set x : ℝ := Real.exp (Real.pi / ((m : ℝ) * t))
          have hx_pos : 0 < x := Real.exp_pos _
          set x_nn : NNReal := ⟨x, hx_pos.le⟩
          have hx_nn_ne : x_nn ≠ 0 := NNReal.coe_ne_zero.mp hx_pos.ne'
          obtain ⟨c, hc⟩ := ideleClassNorm_surjective (K := K) (Units.mk0 x_nn hx_nn_ne)
          have hval := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (hm_pow c)
          have hnorm_c : ((ideleClassNorm c : NNReal) : ℝ) = x := by
            rw [hc]; rfl
          simp only [Units.val_pow_eq_pow_val, HeckeCharacter.normPow_apply, hnorm_c,
            Units.val_one] at hval
          have hcpow : ((x : ℂ) ^ (Complex.I * (t : ℂ))) ^ m =
              Complex.exp ((Real.pi : ℂ) * Complex.I) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
              ← Complex.exp_nat_mul, ← Complex.ofReal_log hx_pos.le]
            congr 1
            dsimp only [x]
            rw [Real.log_exp]
            have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
            have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
            push_cast
            field_simp [hm0, ht0']
          rw [hcpow, Complex.exp_pi_mul_I] at hval
          norm_num at hval
        rw [ht0, Complex.ofReal_zero, mul_zero, HeckeCharacter.normPow_zero] at ht
        exact hχ_def ht
      have hw_eq : unitaryHeckeWeight
          (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character) hshift =
          ψ.character.toUnitaryIdealWeight := by
        refine Subtype.ext (TauCeti.MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
        have hfin := HeckeCharacter.isFiniteOrder_ofRayClassCharacter ψ.character
        have hcond_mod :
            (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character).conductor hfin =
              ψ.conductor := by
          rw [HeckeCharacter.conductor_eq_iff]
          refine ⟨⟨ψ.character, rfl⟩, fun 𝔫 h𝔫 ↦ ?_⟩
          obtain ⟨θ, hθ⟩ := (RayClassCharacter.exists_induced_eq_iff_mem_range
            (Modulus.gcd_dvd_right 𝔫 ψ.conductor) ψ.character).mpr
            (HeckeCharacter.mem_range_ofRayClassCharacter_gcd h𝔫 ⟨ψ.character, rfl⟩)
          have heq' : 𝔫.gcd ψ.conductor = ψ.conductor :=
            (RayClassCharacter.isPrimitive_iff _).mp ψ.isPrimitive
              (𝔫.gcd ψ.conductor) (Modulus.gcd_dvd_right 𝔫 ψ.conductor) θ hθ
          exact heq' ▸ Modulus.gcd_dvd_left 𝔫 ψ.conductor
        have hcond : (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character).finiteConductor =
            ψ.conductor.finitePart := by
          rw [← HeckeCharacter.finitePart_conductor hfin, hcond_mod]
        rw [val_unitaryHeckeWeight, RayClassCharacter.val_toUnitaryIdealWeight]
        by_cases hv : v.asIdeal ∣ ψ.conductor.finitePart
        · have hv' : v.asIdeal ∣
              (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character).finiteConductor :=
            hcond.symm ▸ hv
          have hnot1 : ¬ (finiteConductorModulus
              (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character)).IsCoprimeTo
              v.asIdeal := fun hcop ↦
            (Modulus.isCoprimeTo_iff.mp hcop).2 v ((Modulus.mem_support_iff _ v).mpr hv') dvd_rfl
          have hnot2 : ¬ Ideal.IsPrimeTo v.asIdeal ψ.conductor.support := fun hp ↦
            (Ideal.isPrimeTo_asIdeal_iff.mp hp) ((ψ.conductor.mem_support_iff v).mpr hv)
          rw [heckeMultiplicativeWeight_apply_of_not_isCoprimeTo _ hnot1,
            RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hnot2]
        · have hv' : ¬ v.asIdeal ∣
              (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character).finiteConductor :=
            hcond.symm ▸ hv
          have hv_supp : v ∉ ψ.conductor.support := (ψ.conductor.mem_support_iff v).not.mpr hv
          have hprimeTo : Ideal.IsPrimeTo v.asIdeal ψ.conductor.support :=
            Ideal.isPrimeTo_asIdeal_iff.mpr hv_supp
          obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
          have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
          rw [heckeMultiplicativeWeight_apply_prime _ hv' u hu',
            HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer
              ψ.character hv_supp hu,
            RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hprimeTo]
      have hf_an : AnalyticOnNhd ℂ (heckeLFunctionC ψ.character) {z : ℂ | 0 < z.re} :=
        fun z _ ↦ (differentiable_heckeLFunctionC h1).analyticAt z
      have hf_eq : Set.EqOn (heckeLFunctionC ψ.character)
          (LSeries (TauCeti.normCoeff K (unitaryHeckeWeight
            (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character)
            hshift).toIdealArithmeticFunction)) {z : ℂ | 1 < z.re} := fun z hz ↦ by
        rw [hw_eq]
        exact heckeLFunctionC_eq_LSeries ψ.character hz
      exact unitaryHeckeLFunction_ne_zero_of_one_le_re hshift hnt hf_an hf_eq hge hzero
  have hstrip : s ∈ criticalStrip := (mem_criticalStrip_iff s).mpr ⟨hs_gt0, hs_lt1⟩
  have hprim_eq :
      heckeLFunctionC (PrimitiveRayClassCharacter.of ψ.character).character =
        heckeLFunctionC ψ.character := by
    rw [PrimitiveRayClassCharacter.of_character ψ]
  have hbound := hnoZero ψ.character s hstrip (by rw [hprim_eq]; exact hzero) (Or.inr hs_ne0_im)
  have hlog_comp : Real.log ((Qm : ℝ) * (|s.im| + 3) ^ n) ≤
      (n : ℝ) * Real.log (B * (|s.im| + 3)) := by
    have hQm_pos : (0 : ℝ) < (Qm : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_mul hQm_pos.ne' (by positivity), Real.log_pow,
      Real.log_mul (by linarith : B ≠ 0) (by positivity)]
    have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
    dsimp only [B]
    nlinarith
  have hA_le : A ≤ c_ZFR / (n : ℝ) := min_le_left _ _
  have hlog_pos : 0 < Real.log (B * (|s.im| + 3)) := by
    have h1 : Real.log (3 * B) ≤ Real.log (B * (|s.im| + 3)) :=
      Real.log_le_log (by positivity) (by nlinarith [abs_nonneg s.im])
    linarith
  have hlog2_pos : 0 < Real.log ((Qm : ℝ) * (|s.im| + 3) ^ n) := by
    have hQm_pos : (0 : ℝ) < (Qm : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_mul hQm_pos.ne' (by positivity), Real.log_pow]
    have h1 : 0 ≤ Real.log (Qm : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hQm1)
    have h2 : 1 ≤ Real.log (|s.im| + 3) := by
      have : Real.exp 1 ≤ |s.im| + 3 := by linarith [Real.exp_one_lt_d9, abs_nonneg s.im]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    nlinarith
  have hdiv_le : A / Real.log (B * (|s.im| + 3)) ≤
      c_ZFR / Real.log ((Qm : ℝ) * (|s.im| + 3) ^ n) := by
    calc A / Real.log (B * (|s.im| + 3))
        ≤ (c_ZFR / (n : ℝ)) / Real.log (B * (|s.im| + 3)) :=
          div_le_div_of_nonneg_right hA_le hlog_pos.le
      _ = c_ZFR / ((n : ℝ) * Real.log (B * (|s.im| + 3))) := div_div _ _ _
      _ ≤ c_ZFR / Real.log ((Qm : ℝ) * (|s.im| + 3) ^ n) :=
          div_le_div_of_nonneg_left hc_ZFR.le hlog2_pos hlog_comp
  linarith

/-! ### 2. Theorem B.6.1.3 and Corollary B.6.1.5 for Ray Class Characters -/

/-- **Theorem B.6.1.3 (Logarithmic derivative bound in a classical zero-free region) for primitive
ray class characters.**
For any number field `K` and primitive ray class character `ψ`, there exist constants `A > 0`,
`B ≥ 1` with `A / log (3 * B) ≤ 1 / 2` (so `η(t) = A / log (B * (|t| + 3))` satisfies
`IsZeroFreeProfile η`), and for every `α ∈ (0, 1)`, constants `C > 0` and `T₁ ≥ 2` such that for
all `s : ℂ` with `T₁ ≤ |s.im|` and `1 - α * η |s.im| ≤ s.re`,
`‖logDeriv (heckeLFunctionC ψ.character) s‖ ≤ C * (Real.log |s.im|) ^ 2`. -/
theorem norm_logDeriv_heckeLFunctionC_le_log_sq {K : Type} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) :
    ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧ A / Real.log (3 * B) ≤ 1 / 2 ∧
      ∀ {α : ℝ}, 0 < α → α < 1 →
        ∃ C > (0 : ℝ), ∃ T₁ ≥ (2 : ℝ), ∀ s : ℂ, T₁ ≤ |s.im| →
          1 - α * (A / Real.log (B * (|s.im| + 3))) ≤ s.re →
          ‖logDeriv (heckeLFunctionC ψ.character) s‖ ≤ C * (Real.log |s.im|) ^ 2 := by
  obtain ⟨A, B, hA, hB, hsmall, hzf⟩ := exists_classical_zeroFreeProfile_primitiveRayClass ψ
  obtain ⟨C_conv, hC_conv, hconv⟩ := exists_convexity_bound_primitiveRayClass ψ
  refine ⟨A, B, hA, hB, hsmall, fun {α} hα0 hα1 ↦ ?_⟩
  have hprof := isZeroFreeProfile_classical hA hB hsmall
  let η : ℝ → ℝ := fun t ↦ A / Real.log (B * (|t| + 3))
  have hη_abs (t : ℝ) : η |t| = A / Real.log (B * (|t| + 3)) := by simp [η]
  have hf_diff : DifferentiableOn ℂ (heckeLFunctionC ψ.character)
      {s : ℂ | 1 - η |s.im| < s.re ∧ (2 : ℝ) < |s.im|} := by
    intro s hs
    by_cases h1 : ψ.character = 1
    · have hψ1 : ψ = 1 := (primitive_character_eq_one_iff ψ).mp h1
      subst hψ1
      have hs1 : s ≠ 1 := fun h ↦ by
        have := hs.2; rw [h] at this; simp at this; linarith
      rw [heckeLFunctionC_primitive_one_eq]
      exact (analyticOnNhd_dedekindZetaC_compl_one s hs1).differentiableAt.differentiableWithinAt
    · exact (differentiable_heckeLFunctionC h1 s).differentiableWithinAt
  have hres := norm_logDeriv_le_log_sq_of_zeroFreeProfile (K := K)
    ψ.character.toUnitaryIdealWeight (f := heckeLFunctionC ψ.character)
    (fun s hs ↦ heckeLFunctionC_eq_LSeries ψ.character hs) hprof hα0 hα1
    (T₀ := 2) (C_grow := C_conv) (k_grow := (Module.finrank ℚ K : ℝ))
    le_rfl hC_conv (Nat.cast_nonneg _) hf_diff
    (fun s hre him ↦ hzf s (by rwa [← hη_abs s.im]) him.le)
    (fun s hre him ↦ by
      have hre_half : 1 / 2 ≤ s.re := by
        have hle := hprof.le_half |s.im| (abs_nonneg s.im)
        linarith
      exact hconv s hre_half (by linarith))
  obtain ⟨C, hC, T₁, hT₁, hbd⟩ := hres
  refine ⟨C, hC, T₁, (le_max_right 2 2).trans hT₁, fun s him hre ↦ ?_⟩
  exact hbd s him (by simpa only [abs_abs] using hre)

/-- **Corollary B.6.1.5 (Logarithmic derivative on the 1-line) for primitive ray class characters.**
`‖logDeriv (heckeLFunctionC ψ.character) (1 + t * I)‖ = O((Real.log |t|) ^ 2)` as `|t| → +∞`. -/
theorem isBigO_logDeriv_heckeLFunctionC_one_line {K : Type} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) :
    (fun t : ℝ ↦ logDeriv (heckeLFunctionC ψ.character) ((1 : ℂ) + (t : ℂ) * I))
      =O[cocompact ℝ] fun t : ℝ ↦ (Real.log |t|) ^ 2 := by
  obtain ⟨A, B, hA, hB, hsmall, hthm⟩ := norm_logDeriv_heckeLFunctionC_le_log_sq ψ
  obtain ⟨C, hC, T₁, _, hbd⟩ := hthm (α := 1 / 2) (by norm_num) (by norm_num)
  have hprof := isZeroFreeProfile_classical hA hB hsmall
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_le_abs_cocompact (max T₁ 2)] with t ht
  have ht_abs : T₁ ≤ |t| := (le_max_left T₁ 2).trans ht
  have hη_pos : 0 < A / Real.log (B * (|t| + 3)) := by
    simpa [abs_abs] using hprof.pos |t| (abs_nonneg t)
  have hre : 1 - 1 / 2 * (A / Real.log (B * (|((1 : ℂ) + (t : ℂ) * I).im| + 3))) ≤
      ((1 : ℂ) + (t : ℂ) * I).re := by
    simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, add_im, one_im, mul_im, zero_add]
    linarith
  have him : T₁ ≤ |((1 : ℂ) + (t : ℂ) * I).im| := by simpa using ht_abs
  have h1 := hbd ((1 : ℂ) + (t : ℂ) * I) him hre
  simpa only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
    add_zero, zero_add, Real.norm_of_nonneg (sq_nonneg _)] using h1

/-! ### 3. Theorem B.6.1.6: Polynomial Growth of Reciprocals on the 1-Line -/

/-- **Equations (B.6.1.26)–(B.6.1.27): Uniform polynomial derivative bound on the vertical strip
`[1, 2]` for large `|t|`.**
On `1 ≤ s.re ≤ 2` and `|s.im| ≥ T₂`,
`‖logDeriv (heckeLFunctionC ψ.character) s‖ ≤ A₃ * |s.im|` and
`‖deriv (heckeLFunctionC ψ.character) s‖ ≤ A₄ * |s.im| ^ ([K : ℚ] + 1)`. -/
theorem exists_deriv_bound_heckeLFunctionC_strip {K : Type} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) :
    ∃ (A₃ A₄ T₂ : ℝ), 0 < A₃ ∧ 0 < A₄ ∧ 2 ≤ T₂ ∧
      ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → T₂ ≤ |s.im| →
        ‖logDeriv (heckeLFunctionC ψ.character) s‖ ≤ A₃ * |s.im| ∧
        ‖deriv (heckeLFunctionC ψ.character) s‖ ≤
          A₄ * |s.im| ^ ((Module.finrank ℚ K + 1 : ℕ) : ℝ) := by
  obtain ⟨A, B, hA, hB, hsmall, hthm⟩ := norm_logDeriv_heckeLFunctionC_le_log_sq ψ
  obtain ⟨C, hC, T₁, _, hbd⟩ := hthm (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C_conv, hC_conv, hconv⟩ := exists_convexity_bound_primitiveRayClass ψ
  obtain ⟨A', B', hA', hB', hsmall', hzf⟩ := exists_classical_zeroFreeProfile_primitiveRayClass ψ
  have hprof := isZeroFreeProfile_classical hA hB hsmall
  have hprof' := isZeroFreeProfile_classical hA' hB' hsmall'
  have hlog_sq_le (x : ℝ) (hx : 1 ≤ x) : (Real.log x) ^ 2 ≤ 4 * x := by
    have hsqrt_pos : 0 < √x := Real.sqrt_pos.mpr (by linarith)
    have h1 : Real.log (√x) ≤ √x := (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    have h2 : Real.log x = 2 * Real.log (√x) := by
      rw [Real.log_sqrt (by linarith)]; ring
    have hnn : 0 ≤ Real.log (√x) := Real.log_nonneg (Real.one_le_sqrt.mpr hx)
    have hsq : (Real.log (√x)) ^ 2 ≤ x := by
      calc (Real.log (√x)) ^ 2 ≤ (√x) ^ 2 := pow_le_pow_left₀ hnn h1 2
        _ = x := Real.sq_sqrt (by linarith)
    rw [h2]; nlinarith
  set A₃ : ℝ := 4 * C
  set A₄ : ℝ := A₃ * C_conv
  refine ⟨A₃, A₄, max T₁ 2, by positivity, by positivity, le_max_right _ _,
    fun s hs1 _ him ↦ ?_⟩
  have him_T1 : T₁ ≤ |s.im| := (le_max_left T₁ 2).trans him
  have him_2 : 2 ≤ |s.im| := (le_max_right T₁ 2).trans him
  have hη_pos : 0 < A / Real.log (B * (|s.im| + 3)) := by
    simpa [abs_abs] using hprof.pos |s.im| (abs_nonneg s.im)
  have hη'_pos : 0 < A' / Real.log (B' * (|s.im| + 3)) := by
    simpa [abs_abs] using hprof'.pos |s.im| (abs_nonneg s.im)
  have hre_zf : 1 - 1 / 2 * (A / Real.log (B * (|s.im| + 3))) ≤ s.re := by linarith
  have hld := hbd s him_T1 hre_zf
  have hld_lin : ‖logDeriv (heckeLFunctionC ψ.character) s‖ ≤ A₃ * |s.im| := by
    calc ‖logDeriv (heckeLFunctionC ψ.character) s‖
        ≤ C * (Real.log |s.im|) ^ 2 := hld
      _ ≤ C * (4 * |s.im|) := mul_le_mul_of_nonneg_left (hlog_sq_le |s.im| (by linarith)) hC.le
      _ = A₃ * |s.im| := by dsimp only [A₃]; ring
  refine ⟨hld_lin, ?_⟩
  have hL_bd := hconv s (by linarith) (by linarith)
  have hne : heckeLFunctionC ψ.character s ≠ 0 := hzf s (by linarith) him_2
  have hderiv_eq : deriv (heckeLFunctionC ψ.character) s =
      logDeriv (heckeLFunctionC ψ.character) s * heckeLFunctionC ψ.character s := by
    rw [logDeriv_apply, div_mul_cancel₀ _ hne]
  rw [hderiv_eq, norm_mul]
  have hrpow_eq : |s.im| * |s.im| ^ (Module.finrank ℚ K : ℝ) =
      |s.im| ^ ((Module.finrank ℚ K + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_add (by linarith : 0 < |s.im|), Real.rpow_one,
      mul_comm]
  calc ‖logDeriv (heckeLFunctionC ψ.character) s‖ * ‖heckeLFunctionC ψ.character s‖
      ≤ (A₃ * |s.im|) * (C_conv * |s.im| ^ (Module.finrank ℚ K : ℝ)) :=
        mul_le_mul hld_lin hL_bd (norm_nonneg _) (by positivity)
    _ = A₄ * (|s.im| * |s.im| ^ (Module.finrank ℚ K : ℝ)) := by dsimp only [A₄]; ring
    _ = A₄ * |s.im| ^ ((Module.finrank ℚ K + 1 : ℕ) : ℝ) := by rw [hrpow_eq]

/-- **Theorem B.6.1.6 (Polynomial growth of reciprocals on the 1-line) for primitive ray class
characters.**
There exists an integer `N > 0` such that
`(fun t : ℝ ↦ (heckeLFunctionC ψ.character (1 + t * I))⁻¹) =O[cocompact ℝ]
  (fun t : ℝ ↦ |t| ^ N)`. -/
theorem exists_isBigO_inv_heckeLFunctionC_one_line {K : Type} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) :
    ∃ N : ℕ, 0 < N ∧
      (fun t : ℝ ↦ (heckeLFunctionC ψ.character ((1 : ℂ) + (t : ℂ) * I))⁻¹)
        =O[cocompact ℝ] fun t : ℝ ↦ |t| ^ N := by
  set n : ℕ := Module.finrank ℚ K
  obtain ⟨_, A₄, T₂, _, hA₄, _, hstrip_d⟩ := exists_deriv_bound_heckeLFunctionC_strip ψ
  set ψ₂ : PrimitiveRayClassCharacter K := PrimitiveRayClassCharacter.of (ψ.character ^ 2)
  obtain ⟨C₂, hC₂, hconv₂⟩ := exists_convexity_bound_primitiveRayClass ψ₂
  obtain ⟨Gζ, hGζ_diff, hGζ_eq⟩ := TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K
  have hζ_cont : ContinuousOn (fun σ : ℝ ↦ (σ - 1 : ℂ) * Gζ (σ : ℂ) +
      (NumberField.dedekindZeta_residue K : ℂ)) (Icc 1 2) := by
    have hsub : Set.MapsTo (fun σ : ℝ ↦ (σ : ℂ)) (Icc 1 2)
        {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} := fun σ hσ ↦
      TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K
        (by simpa using hσ.1)
    have h1 : ContinuousOn (fun σ : ℝ ↦ Gζ (σ : ℂ)) (Icc 1 2) :=
      hGζ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn hsub
    exact (((Complex.continuous_ofReal.sub continuous_const).continuousOn.mul h1).add
      continuousOn_const)
  obtain ⟨Mζ₀, hMζ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ_cont
  set Mζ : ℝ := max Mζ₀ 1
  have hMζ_pos : 0 < Mζ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hζ_bound : ∀ σ ∈ Ioc (1 : ℝ) 2, (σ - 1) * ‖NumberField.dedekindZeta K (σ : ℂ)‖ ≤ Mζ := by
    intro σ hσ
    have hσ_icc : σ ∈ Icc (1 : ℝ) 2 := Ioc_subset_Icc_self hσ
    have hσ_gt : 1 < (σ : ℂ).re := by simpa using hσ.1
    have hne1 : (σ : ℂ) - 1 ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hσ.1).ne'
    have heq : ((σ : ℂ) - 1) * NumberField.dedekindZeta K (σ : ℂ) =
        ((σ : ℂ) - 1) * Gζ (σ : ℂ) + (NumberField.dedekindZeta_residue K : ℂ) := by
      have hG := hGζ_eq (σ : ℂ) hσ_gt
      have hsub : NumberField.dedekindZeta K (σ : ℂ) =
          Gζ (σ : ℂ) + (NumberField.dedekindZeta_residue K : ℂ) / ((σ : ℂ) - 1) := by
        linear_combination -hG
      rw [hsub]; field_simp [hne1]
    have hnorm := hMζ₀ σ hσ_icc
    rw [← heq, norm_mul, show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hσ.1).le] at hnorm
    exact hnorm.trans (le_max_left _ _)
  set B₂ : ℝ := C₂ * (2 : ℝ) ^ n * (Ideal.absNorm ψ.conductor.finitePart : ℝ)
  have hcond_pos : (0 : ℝ) < (Ideal.absNorm ψ.conductor.finitePart : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_zero))
  have hB₂_pos : 0 < B₂ := by positivity
  have hL2_bound : ∀ σ ∈ Ioc (1 : ℝ) 2, ∀ t : ℝ, 1 ≤ |t| →
      ‖LSeries (TauCeti.normCoeff K
          (ψ.character.toUnitaryIdealWeight ^ 2).toIdealArithmeticFunction)
          ((σ : ℂ) + 2 * I * (t : ℂ))‖ ≤ B₂ * |t| ^ (n : ℝ) := by
    intro σ hσ t ht
    have hw2 : ψ.character.toUnitaryIdealWeight ^ 2 = (ψ.character ^ 2).toUnitaryIdealWeight := by
      refine Subtype.ext (TauCeti.MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
      rw [TauCeti.UnitaryIdealWeight.val_pow,
        TauCeti.MultiplicativeIdealWeight.pow_apply _ two_ne_zero,
        RayClassCharacter.val_toUnitaryIdealWeight, RayClassCharacter.val_toUnitaryIdealWeight,
        sq (ψ.character), RayClassCharacter.toMultiplicativeIdealWeight_mul,
        TauCeti.MultiplicativeIdealWeight.mul_apply, sq]
    rw [hw2]
    set z : ℂ := (σ : ℂ) + 2 * I * (t : ℂ)
    have hz_re : 1 < z.re := by simp [z, hσ.1]
    have hz_im : |z.im| = 2 * |t| := by
      have : z.im = 2 * t := by simp [z]
      rw [this, abs_mul, abs_of_pos zero_lt_two]
    rw [← heckeLFunctionC_eq_LSeries (ψ.character ^ 2) hz_re,
      heckeLFunctionC_eq_primitive (ψ.character ^ 2) hz_re, norm_mul]
    have h1 := hconv₂ z (by simp [z]; linarith [hσ.1]) (by rw [hz_im]; linarith)
    rw [hz_im, Real.mul_rpow zero_le_two (abs_nonneg t), Real.rpow_natCast] at h1
    have h2 := norm_eulerCorrection_le_absNorm (ψ.character ^ 2) (s := z)
      (by simp [z]; linarith [hσ.1])
    calc ‖heckeLFunctionC ψ₂.character z‖ * ‖ψ₂.character.eulerCorrection ψ.conductor z‖
        ≤ (C₂ * (2 ^ n * |t| ^ (n : ℝ))) * (Ideal.absNorm ψ.conductor.finitePart : ℝ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = B₂ * |t| ^ (n : ℝ) := by dsimp only [B₂]; ring
  set B : ℝ := (Mζ ^ 3 * B₂) ^ (1 / 4 : ℝ)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  set α : ℝ := (n : ℝ) / 4
  set β : ℝ := ((n + 1 : ℕ) : ℝ)
  set N : ℕ := 3 * (n + 1) + n
  have hN_pos : 0 < N := by omega
  have hN_cast : (N : ℝ) = 3 * β + 4 * α := by
    dsimp only [N, α, β]; push_cast; ring
  refine ⟨N, hN_pos, IsBigO.of_bound (16 * A₄ ^ 3 * B ^ 4) ?_⟩
  set T₃ : ℝ := max T₂ (max 2 ((2 * A₄ * B)⁻¹ + 1))
  filter_upwards [eventually_le_abs_cocompact T₃] with t ht_ge
  have ht_T2 : T₂ ≤ |t| := (le_max_left _ _).trans ht_ge
  have ht_2 : 2 ≤ |t| := ((le_max_left _ _).trans (le_max_right _ _)).trans ht_ge
  have ht_1 : 1 ≤ |t| := by linarith
  have ht_inv : (2 * A₄ * B)⁻¹ ≤ |t| := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans ht_ge
    linarith
  have hdiff_seg : ∀ x ∈ Icc (1 : ℝ) 2,
      DifferentiableAt ℂ (heckeLFunctionC ψ.character) ((x : ℂ) + (t : ℂ) * I) := by
    intro x _
    by_cases h1 : ψ.character = 1
    · have hψ1 : ψ = 1 := (primitive_character_eq_one_iff ψ).mp h1
      subst hψ1
      have hne1 : (x : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h
        have ht0 : t = 0 := by simpa using congrArg Complex.im h
        rw [ht0, abs_zero] at ht_1; linarith
      rw [heckeLFunctionC_primitive_one_eq]
      exact (analyticOnNhd_dedekindZetaC_compl_one _ hne1).differentiableAt
    · exact differentiable_heckeLFunctionC h1 _
  have hcont_d : ContinuousOn
      (fun x : ℝ ↦ deriv (heckeLFunctionC ψ.character) ((x : ℂ) + (t : ℂ) * I)) (Icc 1 2) := by
    have han : AnalyticOnNhd ℂ (heckeLFunctionC ψ.character) {z : ℂ | z ≠ 1} := by
      intro z hz
      by_cases h1 : ψ.character = 1
      · have hψ1 : ψ = 1 := (primitive_character_eq_one_iff ψ).mp h1
        subst hψ1
        rw [heckeLFunctionC_primitive_one_eq]
        exact analyticOnNhd_dedekindZetaC_compl_one z hz
      · exact (differentiable_heckeLFunctionC h1).analyticAt z
    have hd_cont : ContinuousOn (deriv (heckeLFunctionC ψ.character)) {z : ℂ | z ≠ 1} :=
      han.deriv.continuousOn
    refine hd_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ ↦ ?_
    intro h
    have ht0 : t = 0 := by simpa using congrArg Complex.im h
    rw [ht0, abs_zero] at ht_1
    linarith
  have h341 : ∀ σ ∈ Ioc (1 : ℝ) 2,
      (σ - 1) ^ (3 / 4 : ℝ) / (B * |t| ^ α) ≤
        ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖ := by
    intro σ hσ
    have h1 := ψ.character.toUnitaryIdealWeight.norm_dedekindZeta_threeFourOne_ge_one hσ.1 t
    rw [norm_mul, norm_mul, norm_pow, norm_pow] at h1
    have hL_eq : LSeries (TauCeti.normCoeff K
        ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction)
        ((σ : ℂ) + I * (t : ℂ)) = heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I) := by
      rw [mul_comm I (t : ℂ), heckeLFunctionC_eq_LSeries ψ.character (by simp [hσ.1])]
    rw [hL_eq] at h1
    have hζ_le := hζ_bound σ hσ
    have hL2_le := hL2_bound σ hσ t ht_1
    have hσ1_pos : 0 < σ - 1 := sub_pos.mpr hσ.1
    have hprod_ge : (σ - 1) ^ 3 ≤
        (Mζ ^ 3 * (B₂ * |t| ^ (n : ℝ))) *
          ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
      have hmul : (σ - 1) ^ 3 * 1 ≤ (σ - 1) ^ 3 *
          (‖NumberField.dedekindZeta K (σ : ℂ)‖ ^ 3 *
            ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
            ‖LSeries (TauCeti.normCoeff K
              (ψ.character.toUnitaryIdealWeight ^ 2).toIdealArithmeticFunction)
              ((σ : ℂ) + 2 * I * (t : ℂ))‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hrearr : (σ - 1) ^ 3 * (‖NumberField.dedekindZeta K (σ : ℂ)‖ ^ 3 *
            ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
            ‖LSeries (TauCeti.normCoeff K
              (ψ.character.toUnitaryIdealWeight ^ 2).toIdealArithmeticFunction)
              ((σ : ℂ) + 2 * I * (t : ℂ))‖) =
          ((σ - 1) * ‖NumberField.dedekindZeta K (σ : ℂ)‖) ^ 3 *
            ‖LSeries (TauCeti.normCoeff K
              (ψ.character.toUnitaryIdealWeight ^ 2).toIdealArithmeticFunction)
              ((σ : ℂ) + 2 * I * (t : ℂ))‖ *
            ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by ring
      rw [mul_one, hrearr] at hmul
      refine hmul.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hζ_le 3) hL2_le
        (norm_nonneg _) (by positivity)
    have h4pow : ((σ - 1) ^ (3 / 4 : ℝ)) ^ 4 ≤
        (B * |t| ^ α * ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖) ^ 4 := by
      have hlhs : ((σ - 1) ^ (3 / 4 : ℝ)) ^ 4 = (σ - 1) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hσ1_pos.le]
        norm_num
      have hrhs : (B * |t| ^ α * ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖) ^ 4 =
          Mζ ^ 3 * (B₂ * |t| ^ (n : ℝ)) *
            ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
        rw [mul_pow, mul_pow]
        have hB4 : B ^ 4 = Mζ ^ 3 * B₂ := by
          dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have ht4 : (|t| ^ α) ^ 4 = |t| ^ (n : ℝ) := by
          dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
          congr 1; push_cast; ring
        rw [hB4, ht4]; ring
      rw [hlhs, hrhs]; exact hprod_ge
    have hroot : (σ - 1) ^ (3 / 4 : ℝ) ≤
        B * |t| ^ α * ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * I)‖ :=
      le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) h4pow
    rwa [div_le_iff₀' (by positivity)]
  have hderiv_seg : ∀ x ∈ Icc (1 : ℝ) 2,
      ‖deriv (heckeLFunctionC ψ.character) ((x : ℂ) + (t : ℂ) * I)‖ ≤ A₄ * |t| ^ β := by
    intro x hx
    have h := (hstrip_d ((x : ℂ) + (t : ℂ) * I) (by simp [hx.1]) (by simp [hx.2])
      (by simpa using ht_T2)).2
    simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] using h
  have hstep : (2 * A₄ * B * |t| ^ (α + β)) ^ (-(4 : ℝ)) ≤ 2 - 1 := by
    have hge1 : 1 ≤ 2 * A₄ * B * |t| ^ (α + β) := by
      have hab_ge1 : (1 : ℝ) ≤ α + β := by dsimp only [α, β]; push_cast; linarith
      have ht_pow : |t| ≤ |t| ^ (α + β) := by
        simpa using Real.rpow_le_rpow_of_exponent_le ht_1 hab_ge1
      have h2AB_pos : 0 < 2 * A₄ * B := by positivity
      calc (1 : ℝ) = 2 * A₄ * B * (2 * A₄ * B)⁻¹ := (mul_inv_cancel₀ h2AB_pos.ne').symm
        _ ≤ 2 * A₄ * B * |t| := mul_le_mul_of_nonneg_left ht_inv h2AB_pos.le
        _ ≤ 2 * A₄ * B * |t| ^ (α + β) := mul_le_mul_of_nonneg_left ht_pow h2AB_pos.le
    rw [show (2 : ℝ) - 1 = 1 by norm_num]
    exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
  have hres := inv_norm_le_of_threeFourOne_and_deriv_bound (σ₀ := 2) ht_1 hA₄ hB_pos
    hdiff_seg hcont_d h341 hderiv_seg hstep
  rw [norm_inv, Real.norm_of_nonneg (pow_nonneg (abs_nonneg t) N), ← Real.rpow_natCast |t| N,
    hN_cast]
  exact hres

end TauCeti.LFunctions
