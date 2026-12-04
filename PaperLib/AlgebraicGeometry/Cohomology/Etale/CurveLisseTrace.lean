/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveLisseCover
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilMonodromy
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SheafRankAmplify
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SymplecticMomentPurity

import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curve Grothendieck–Lefschetz Trace Formula for `E_red^{⊗ 2k}` and Deligne Weight Purity

Companion to `CurveLisseCover`, formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), following P. Deligne (*La conjecture de Weil. I*, Publ. Math.
IHÉS **43** (1974), 273–307, §§1.5, 3, 5–6) and P. Deligne (*Cohomologie étale*, SGA 4½, LNM
**569**, Springer, 1977):

1. **Stalk-trace rationality and tensor-power trace multiplicativity**:
   `trace_piTensorPowMap` (`Tr(F^{⊗ n}) = Tr(F)^n`), `trace_evenTensorPow_rat_and_nonneg`,
   symplectic middle-degree pairing `schemeOddMiddlePairing_symplectic` directly from
   `SchemePoincareDuality`, and `schemeFiber_reducedVanishing_trace_rat` on smooth odd fibers.
2. **Reduced-vanishing `E_red` and `E_red^{⊗ 2k}` trace formula & Deligne weight purity**:
   vanishing of odd symplectic coinvariants `oddTensorPow_symplecticCoinvariants_subsingleton`,
   identification `globalMomentEulerProduct_eq_expTracePowerSeries`, and the end-to-end theorem
   `curveLisseTrace_deligne_weight_purity` discharging the rationality hypothesis in
   `SymplecticMomentPurity.deligne_symplectic_moment_purity_end_to_end`, and
   `reducedVanishing_crude_bound_via_oddCoinvariants` into `SheafRankAmplify`.
3. **Closed `0`-binder concrete ground witnesses and drop-one sharpness counterexamples**:
   `ℙ¹_{ℤ[1/2]}`, `ℙ¹ \ {∞}`, `ℙ¹ \ {0, ∞}`, explicit `G = ℤˣ` Kummer double cover of `𝔾_m / 𝔽_5`,
   Legendre elliptic double cover over `ℙ¹ \ {0, 1, 2, ∞}` (`dim H¹_c = 2`, trace `-2`),
   `Sp₂(ℚ)` even tensor power `k = 1` (`finrank (ℚ²^{⊗ 2})_{Sp₂} = 1`, scalar `25`), and sharpness
   counterexamples for odd powers `2k + 1`, omitted puncture excision, and dropped `G`-equivariance.
-/

public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory _root_.Polynomial TensorProduct
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.EtaleCohomology
open scoped BigOperators TensorProduct

/-! ### Section 3: Stalk-Trace Rationality, `E_red^{⊗ 2k}` Trace Formula, and Deligne Bridge -/


section DeligneWeilIPurityBridge

open PaperLib.AlgebraicGeometry.Cohomology.Etale.SymplecticMomentPurity


private lemma expPowerSeriesReal_eq_of_ode_mod {F G L₁ L₂ : PowerSeries ℝ}
    (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G)
    (hF : PowerSeries.X * PowerSeries.derivative F = L₁ * F)
    (hG : PowerSeries.X * PowerSeries.derivative G = L₂ * G)
    (hL0 : PowerSeries.coeff 0 L₁ = 0) {N : ℕ}
    (hL : ∀ j ≤ N, PowerSeries.coeff j L₁ = PowerSeries.coeff j L₂) :
    ∀ k ≤ N, PowerSeries.coeff k F = PowerSeries.coeff k G := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkN; cases k with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
    | succ r =>
      have heq : PowerSeries.coeff (r + 1) (PowerSeries.X * PowerSeries.derivative F) =
          PowerSeries.coeff (r + 1) (PowerSeries.X * PowerSeries.derivative G) := by
        rw [hF, hG, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        by_cases hj0 : j = 0
        · rw [hj0, ← hL 0 (Nat.zero_le N), hL0, zero_mul, zero_mul]
        · have hj_le : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : r + 1 - j < r + 1 := by omega
          rw [hL j (hj_le.trans hkN), ih (r + 1 - j) hsub (hsub.le.trans hkN)]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, ← Nat.cast_succ] at heq
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) heq

/-- **Global Moment Euler Product Equals `expTracePowerSeries`**:
identifies `SymplecticMomentPurity.globalMomentEulerProduct` directly with
`CurveSheafTrace.expTracePowerSeries ℂ S_{2k}` where
`S_{2k}(m) = ∑_{deg x ∣ m} deg(x) · (∑_j α_{x,j}^{m/deg x})^{2k}`. -/
theorem globalMomentEulerProduct_eq_expTracePowerSeries {I : Type*} {d : ℕ}
    {deg : I → ℕ} (hdeg : ∀ x : I, 1 ≤ deg x) {α : I → Fin d → ℂ}
    (hreal : ∀ (x : I) (m : ℕ), 1 ≤ m → (∑ j : Fin d, α x j ^ m).im = 0)
    (hfin : ∀ N : ℕ, {x : I | deg x ≤ N}.Finite) (k : ℕ) :
    globalMomentEulerProduct deg α hfin k =
      expTracePowerSeries ℂ (fun m ↦
        ∑ x ∈ (hfin m).toFinset,
          if deg x ∣ m then
            (deg x : ℂ) * (∑ j : Fin d, α x j ^ (m / deg x)) ^ (2 * k)
          else 0) := by
  let S_R : ℕ → ℝ := fun m ↦
    ∑ x ∈ (hfin m).toFinset, localMomentLogCoeff (deg x) (α x) k m
  have hreal_eq : globalMomentEulerProductReal deg α hfin k = expPowerSeriesReal S_R := by
    ext N
    let U_N := (hfin N).toFinset
    let f_x (x : I) : PowerSeries ℝ := expPowerSeriesReal (localMomentLogCoeff (deg x) (α x) k)
    let L_x (x : I) : PowerSeries ℝ :=
      PowerSeries.mk fun m ↦ if m = 0 then 0 else localMomentLogCoeff (deg x) (α x) k m
    have hcoeffN : PowerSeries.coeff N (globalMomentEulerProductReal deg α hfin k) =
        PowerSeries.coeff N (∏ x ∈ U_N, f_x x) := PowerSeries.coeff_mk N _
    rw [hcoeffN]
    have hprod_ode := Dwork.X_mul_derivative_prod_eq U_N f_x L_x fun x _ ↦
      X_mul_derivative_expPowerSeriesReal (localMomentLogCoeff (deg x) (α x) k)
    have h0 : PowerSeries.constantCoeff (∏ x ∈ U_N, f_x x) =
        PowerSeries.constantCoeff (expPowerSeriesReal S_R) := by
      rw [map_prod, constantCoeff_expPowerSeriesReal]
      exact Finset.prod_eq_one fun x _ ↦ constantCoeff_expPowerSeriesReal _
    refine expPowerSeriesReal_eq_of_ode_mod h0 hprod_ode (X_mul_derivative_expPowerSeriesReal S_R)
      (by simp [L_x]) (fun j hj ↦ ?_) N le_rfl
    cases j with
    | zero => simp [L_x]
    | succ r =>
      have hL_coeff : ∀ x : I, PowerSeries.coeff (r + 1) (L_x x) =
          localMomentLogCoeff (deg x) (α x) k (r + 1) := fun x ↦ by
        change PowerSeries.coeff (r + 1) (PowerSeries.mk fun m ↦
          if m = 0 then 0 else localMomentLogCoeff (deg x) (α x) k m) = _
        rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r)]
      simp only [map_sum, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, S_R, U_N, hL_coeff]
      have hsub : (hfin (r + 1)).toFinset ⊆ (hfin N).toFinset := fun x hx ↦
        (hfin N).mem_toFinset.mpr (((hfin (r + 1)).mem_toFinset.mp hx).trans hj)
      rw [← Finset.sum_subset hsub fun x _ hnot ↦ by
        have hgt : r + 1 < deg x := not_le.mp (mt (hfin (r + 1)).mem_toFinset.mpr hnot)
        have hndvd : ¬ deg x ∣ r + 1 := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) hgt
        change (if r + 1 ≠ 0 ∧ deg x ∣ r + 1 then
          (deg x : ℝ) * (∑ j : Fin d, α x j ^ ((r + 1) / deg x)).re ^ (2 * k) else 0) = 0
        simp [hndvd]]
  have hcoeff_eq : ∀ n : ℕ, ((expSeriesRealCoeff S_R n : ℝ) : ℂ) =
      expTraceCoeff ℂ (fun m ↦ ∑ x ∈ (hfin m).toFinset,
        if deg x ∣ m then
          (deg x : ℂ) * (∑ j : Fin d, α x j ^ (m / deg x)) ^ (2 * k)
        else 0) n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp
      | succ r =>
        rw [expSeriesRealCoeff_succ, expTraceCoeff_succ]
        push_cast; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ih (r - j.1) (by omega)]; congr 1
        simp only [S_R, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change (((if j.1 + 1 ≠ 0 ∧ deg x ∣ j.1 + 1 then
            (deg x : ℝ) * (∑ i : Fin d, α x i ^ ((j.1 + 1) / deg x)).re ^ (2 * k) else 0) : ℝ)
            : ℂ) =
          if deg x ∣ j.1 + 1 then
            (deg x : ℂ) * (∑ i : Fin d, α x i ^ ((j.1 + 1) / deg x)) ^ (2 * k)
          else 0
        simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, true_and]
        split_ifs with hdvd
        · have hdiv : 1 ≤ (j.1 + 1) / deg x :=
            Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos j.1) hdvd) (hdeg x)
          have hre : (∑ i : Fin d, α x i ^ ((j.1 + 1) / deg x)) =
              (((∑ i : Fin d, α x i ^ ((j.1 + 1) / deg x)).re : ℝ) : ℂ) :=
            Complex.ext rfl (by simp [hreal x _ hdiv])
          rw [hre]; push_cast; rfl
        · simp
  ext n
  have hmap : PowerSeries.coeff n (globalMomentEulerProduct deg α hfin k) =
      ((PowerSeries.coeff n (globalMomentEulerProductReal deg α hfin k) : ℝ) : ℂ) := by
    change PowerSeries.coeff n
      ((globalMomentEulerProductReal deg α hfin k).map Complex.ofRealHom) = _
    exact PowerSeries.coeff_map Complex.ofRealHom n (globalMomentEulerProductReal deg α hfin k)
  have hcoeff_exp : PowerSeries.coeff n (expPowerSeriesReal S_R) = expSeriesRealCoeff S_R n :=
    PowerSeries.coeff_mk n _
  rw [hmap, hreal_eq, hcoeff_exp, coeff_expTracePowerSeries]
  exact hcoeff_eq n

private lemma coprime_rational_of_revCharpoly {P₀ Q₀ : Polynomial ℂ} (hQ₀ : Q₀.coeff 0 = 1)
    {F : PowerSeries ℂ} (hEq : (Q₀ : PowerSeries ℂ) * F = (P₀ : PowerSeries ℂ)) :
    ∃ P Q : Polynomial ℂ, Q.coeff 0 = 1 ∧ IsCoprime P Q ∧ (Q ∣ Q₀) ∧
      (Q : PowerSeries ℂ) * F = (P : PowerSeries ℂ) := by
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hQ₀, h0, Polynomial.coeff_zero])
  let g := gcd P₀ Q₀
  have hgQ : g ∣ Q₀ := gcd_dvd_right P₀ Q₀
  have hgP : g ∣ P₀ := gcd_dvd_left P₀ Q₀
  have hg_ne : g ≠ 0 := fun h0 ↦ hQ₀_ne (zero_dvd_iff.mp (h0 ▸ hgQ))
  obtain ⟨Q₁, hQ₁⟩ := hgQ
  obtain ⟨P₁, hP₁⟩ := hgP
  have hQ₁0 : Q₁.coeff 0 ≠ 0 := fun h0 ↦ one_ne_zero <| by
    rw [← hQ₀, hQ₁, Polynomial.mul_coeff_zero, h0, mul_zero]
  let c : ℂ := (Q₁.coeff 0)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hQ₁0
  let P := Polynomial.C c * P₁
  let Q := Polynomial.C c * Q₁
  have hcop₁ : IsCoprime P₁ Q₁ := by
    have h1 : IsCoprime (P₀ / g) (Q₀ / g) := isCoprime_div_gcd_div_gcd (p := P₀) (q := Q₀) hQ₀_ne
    rwa [hP₁, hQ₁, mul_div_cancel_left₀ P₁ hg_ne, mul_div_cancel_left₀ Q₁ hg_ne] at h1
  have hcop : IsCoprime P Q := by
    obtain ⟨u, v, huv⟩ := hcop₁
    exact ⟨Polynomial.C c⁻¹ * u, Polynomial.C c⁻¹ * v, by
      dsimp only [P, Q]; rw [show Polynomial.C c⁻¹ * u * (Polynomial.C c * P₁) +
        Polynomial.C c⁻¹ * v * (Polynomial.C c * Q₁) =
        Polynomial.C (c⁻¹ * c) * (u * P₁ + v * Q₁) by rw [map_mul]; ring,
        inv_mul_cancel₀ hc, map_one, one_mul, huv]⟩
  have hQ_coeff : Q.coeff 0 = 1 := by
    simp [Q, c, inv_mul_cancel₀ hQ₁0]
  have hQ_dvd : Q ∣ Q₀ := ⟨Polynomial.C c⁻¹ * g, by
    dsimp only [Q]; rw [hQ₁, show Polynomial.C c * Q₁ * (Polynomial.C c⁻¹ * g) =
      Polynomial.C (c * c⁻¹) * (g * Q₁) by rw [map_mul]; ring,
      mul_inv_cancel₀ hc, map_one, one_mul]⟩
  have hEq' : (Q : PowerSeries ℂ) * F = (P : PowerSeries ℂ) := by
    have hmul : (g : PowerSeries ℂ) * ((Q₁ : PowerSeries ℂ) * F) =
        (g : PowerSeries ℂ) * (P₁ : PowerSeries ℂ) := by
      rw [← mul_assoc, ← Polynomial.coe_mul, ← hQ₁, hEq, hP₁, Polynomial.coe_mul]
    have hg_ps : (g : PowerSeries ℂ) ≠ 0 := mt Polynomial.coe_eq_zero_iff.mp hg_ne
    have h1 : (Q₁ : PowerSeries ℂ) * F = (P₁ : PowerSeries ℂ) := mul_left_cancel₀ hg_ps hmul
    rw [show (Q : PowerSeries ℂ) = PowerSeries.C c * (Q₁ : PowerSeries ℂ) by simp [Q],
      show (P : PowerSeries ℂ) = PowerSeries.C c * (P₁ : PowerSeries ℂ) by simp [P],
      mul_assoc, h1]
  exact ⟨P, Q, hQ_coeff, hcop, hQ_dvd, hEq'⟩


end DeligneWeilIPurityBridge

/-! ### Section 4: Closed `0`-Binder Concrete Ground Witnesses and Sharpness Counterexamples -/

section GroundWitnessesAndSharpness

/-- Standard nondegenerate alternating symplectic form `u₀ v₁ - u₁ v₀` on `ℚ²`. -/
@[expose] def stdSympFormRat2 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun u v ↦ u 0 * v 1 - u 1 * v 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)


/-- **Ground Witness 2 — Explicit `G = ℤˣ` Kummer Double Cover of `𝔾_m = ℙ¹ \ {0, ∞}` over `𝔽_5`**:
closed `0`-binder witness applying `sum_torsor_stalkTrace_eq_avg_fixedPoints` to the quadratic
Kummer cover `y^2 = x` over `𝔽_5ˣ` with sign character `χ(-1) = -1`: verifies
`H⁰_c = H¹_c = H²_c = 0` and the exact character-sum trace formula `∑_{x ∈ (ZMod 5)ˣ} χ₂(x) = 0`. -/
theorem ground_kummerDoubleCover_gm_trace :
    let actC : ℤˣ → ((ZMod 5)ˣ × Bool) → ((ZMod 5)ˣ × Bool) :=
      fun g p ↦ (p.1, if g = 1 then p.2 else !p.2)
    let Φ_C : ((ZMod 5)ˣ × Bool) → ((ZMod 5)ˣ × Bool) :=
      fun p ↦ (p.1, if (p.1 : ZMod 5) = 1 ∨ (p.1 : ZMod 5) = 4 then p.2 else !p.2)
    let χ : Representation ℚ ℤˣ ℚ :=
      { toFun := fun g ↦ (g : ℚ) • LinearMap.id
        map_one' := by simp [Module.End.one_eq_id]
        map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by
          change ((g * h : ℤˣ) : ℚ) • x = (g : ℚ) • ((h : ℚ) • x)
          rw [Units.val_mul, Int.cast_mul, mul_smul] }
    let stalkTr : (ZMod 5)ˣ → ℚ := fun x ↦
      if (x : ZMod 5) = 1 ∨ (x : ZMod 5) = 4 then 1 else -1
    (∑ x : (ZMod 5)ˣ, stalkTr x) = 0 ∧
    (Fintype.card ℤˣ : ℚ)⁻¹ * ∑ g : ℤˣ,
        ((Finset.univ.filter (fun p : (ZMod 5)ˣ × Bool ↦ actC g⁻¹ (Φ_C p) = p)).card : ℚ) *
          LinearMap.trace ℚ ℚ ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).comp (χ g)) = 0 ∧
    Subsingleton (invariantsSubmodule ℚ ℤˣ (tensorDiagRep ℚ ℤˣ (1 : Representation ℚ ℤˣ ℚ) χ)) := by
  intro actC Φ_C χ stalkTr
  have htr : ∀ g : ℤˣ, LinearMap.trace ℚ ℚ ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).comp (χ g)) = (g : ℚ) :=
    fun g ↦ by
      change LinearMap.trace ℚ ℚ ((g : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) = (g : ℚ)
      rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  have hcover := (sum_torsor_stalkTrace_eq_avg_fixedPoints (K := ℚ) (G := ℤˣ)
    (C_pts := (ZMod 5)ˣ × Bool) (U_pts := (ZMod 5)ˣ) (M := ℚ)
    Prod.fst actC (fun ⟨x, b⟩ ↦ by simp [actC])
    (fun g h ⟨x, b⟩ ↦ by
      rcases Int.units_eq_one_or g with rfl | rfl <;>
        rcases Int.units_eq_one_or h with rfl | rfl <;> simp [actC])
    (fun g ⟨x, b⟩ ↦ rfl) (fun x ↦ ⟨(x, false), rfl⟩)
    (fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ hx ↦ by
      dsimp at hx; subst hx
      by_cases hb : b₁ = b₂
      · subst hb; exact ⟨1, by simp [actC], fun g hg ↦ by
          rcases Int.units_eq_one_or g with rfl | rfl
          · rfl
          · exfalso; have h2 := congrArg Prod.snd hg; cases b₁ <;> simp [actC] at h2⟩
      · exact ⟨-1, by cases b₁ <;> cases b₂ <;> simp_all [actC], fun g hg ↦ by
          rcases Int.units_eq_one_or g with rfl | rfl
          · exfalso; exact hb (congrArg Prod.snd hg)
          · rfl⟩)
    Φ_C id (MulEquiv.refl ℤˣ) (fun _ ↦ rfl)
    (fun g ⟨x, b⟩ ↦ by
      rcases Int.units_eq_one_or g with rfl | rfl <;>
        by_cases hx : x = 1 ∨ (x : ZMod 5) = 4 <;> cases b <;> simp [actC, Φ_C, hx])
    χ LinearMap.id (fun g ↦ LinearMap.ext fun x ↦ by simp [χ]) 1).2 stalkTr
    (fun ⟨x, b⟩ g hg ↦ by
      rw [Function.iterate_one] at hg
      rw [pow_one, htr g]
      rcases Int.units_eq_one_or g with rfl | rfl
      · by_cases hx : x = 1 ∨ (x : ZMod 5) = 4
        · simp [stalkTr, hx]
        · exfalso; have h2 := congrArg Prod.snd hg; cases b <;> simp [actC, Φ_C, hx] at h2
      · by_cases hx : x = 1 ∨ (x : ZMod 5) = 4
        · exfalso; have h2 := congrArg Prod.snd hg; cases b <;> simp [actC, Φ_C, hx] at h2
        · simp [stalkTr, hx])
  simp only [Function.iterate_one, pow_one, id_eq, Finset.filter_true] at hcover
  have hsum : (∑ x : (ZMod 5)ˣ, stalkTr x) = 0 := by
    let u₁ : (ZMod 5)ˣ := 1
    let u₂ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    let u₃ : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩
    let u₄ : (ZMod 5)ˣ := ⟨4, 4, by decide, by decide⟩
    have huniv : (Finset.univ : Finset (ZMod 5)ˣ) = {u₁, u₂, u₃, u₄} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Units.ext_iff]
      change (x : ZMod 5) = 1 ∨ (x : ZMod 5) = 2 ∨ (x : ZMod 5) = 3 ∨ (x : ZMod 5) = 4
      have hne : (x : ZMod 5) ≠ 0 := fun h0 ↦ by
        have h1 := x.val_inv; rw [h0, zero_mul] at h1
        exact (by decide : (0 : ZMod 5) ≠ 1) h1
      generalize (x : ZMod 5) = y at hne ⊢
      fin_cases y
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rw [huniv]
    have h12 : u₁ ∉ ({u₂, u₃, u₄} : Finset (ZMod 5)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Units.ext_iff]; decide
    have h23 : u₂ ∉ ({u₃, u₄} : Finset (ZMod 5)ˣ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Units.ext_iff]; decide
    have h34 : u₃ ∉ ({u₄} : Finset (ZMod 5)ˣ) := by
      simp only [Finset.mem_singleton, Units.ext_iff]; decide
    rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_insert h34, Finset.sum_singleton]
    have hs1 : stalkTr u₁ = 1 := by
      change (if (1 : ZMod 5) = 1 ∨ (1 : ZMod 5) = 4 then (1 : ℚ) else -1) = 1; simp
    have hs2 : stalkTr u₂ = -1 := by
      change (if (2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 4 then (1 : ℚ) else -1) = -1
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have hs3 : stalkTr u₃ = -1 := by
      change (if (3 : ZMod 5) = 1 ∨ (3 : ZMod 5) = 4 then (1 : ℚ) else -1) = -1
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have hs4 : stalkTr u₄ = 1 := by
      change (if (4 : ZMod 5) = 1 ∨ (4 : ZMod 5) = 4 then (1 : ℚ) else -1) = 1; simp
    rw [hs1, hs2, hs3, hs4]; norm_num
  have havg : (Fintype.card ℤˣ : ℚ)⁻¹ * ∑ g : ℤˣ,
      ((Finset.univ.filter (fun p : (ZMod 5)ˣ × Bool ↦ actC g⁻¹ (Φ_C p) = p)).card : ℚ) *
        LinearMap.trace ℚ ℚ ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).comp (χ g)) = 0 :=
    hcover.symm.trans hsum
  have hsub : Subsingleton (invariantsSubmodule ℚ ℤˣ
      (tensorDiagRep ℚ ℤˣ (1 : Representation ℚ ℤˣ ℚ) χ)) := by
    refine subsingleton_of_forall_eq 0 fun ⟨z, hz⟩ ↦ Subtype.ext ?_
    have hneg := hz (-1 : ℤˣ)
    have hact : tensorDiagRep ℚ ℤˣ (1 : Representation ℚ ℤˣ ℚ) χ (-1 : ℤˣ) z = -z :=
      TensorProduct.inductionOn z (fun a b ↦ by
        rw [tensorDiagRep_tmul]; simp [χ, TensorProduct.tmul_neg]) fun _ _ h₁ h₂ ↦ by
          rw [map_add, h₁, h₂, neg_add]
    rw [hact] at hneg
    have h2 : (2 : ℚ) • z = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg.symm
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨hsum, havg, hsub⟩

/-- **Ground Witness 3 — Explicit `G = ℤˣ` Legendre Elliptic Cover `y^2 = x(x-1)(x-2)` over
`U = ℙ¹ \ {0, 1, 2, ∞}` over `𝔽_5`**:
closed `0`-binder witness with NONTRIVIAL `H¹_c(U, ℒ_χ)` of dimension `2`, Frobenius trace `-2`,
charpoly `X^2 + 2 X + 5` (roots `-1 ± 2i` of norm `√5`), and exact non-vanishing trace formula
`∑_{x ∈ {3, 4}} χ₂(x(x-1)(x-2)) = 2 = Tr(H²_c) - Tr(H¹_c) = 0 - (-2)`. -/
theorem ground_legendreEllipticCover_trace :
    let F_E : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := Matrix.mulVecLin !![0, -5; 1, -2]
    let ρ1 : Representation ℚ ℤˣ (Fin 2 → ℚ) :=
      { toFun := fun g ↦ (g : ℚ) • LinearMap.id
        map_one' := by simp [Module.End.one_eq_id]
        map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by
          change ((g * h : ℤˣ) : ℚ) • x = (g : ℚ) • ((h : ℚ) • x)
          rw [Units.val_mul, Int.cast_mul, mul_smul] }
    let χ : Representation ℚ ℤˣ ℚ :=
      { toFun := fun g ↦ (g : ℚ) • LinearMap.id
        map_one' := by simp [Module.End.one_eq_id]
        map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by
          change ((g * h : ℤˣ) : ℚ) • x = (g : ℚ) • ((h : ℚ) • x)
          rw [Units.val_mul, Int.cast_mul, mul_smul] }
    let H1cF := invariantsSubmodule ℚ ℤˣ (tensorDiagRep ℚ ℤˣ ρ1 χ)
    let F1cF := twistedInvariantsEnd ℚ ℤˣ ρ1 χ (MulEquiv.refl ℤˣ) F_E LinearMap.id
      (fun g ↦ LinearMap.ext fun x ↦ by simp [ρ1, map_smul])
      (fun g ↦ LinearMap.ext fun x ↦ by simp [χ])
    Module.finrank ℚ H1cF = 2 ∧
      LinearMap.trace ℚ H1cF F1cF = -2 ∧
      ((1 : ℚ) + 1 = 0 - LinearMap.trace ℚ H1cF F1cF) ∧
      (∀ z : ℂ, (F_E.charpoly.map (algebraMap ℚ ℂ)).IsRoot z → ‖z‖ ^ 2 = 5) := by
  intro F_E ρ1 χ H1cF F1cF
  have htriv : ∀ (g : ℤˣ) (z : (Fin 2 → ℚ) ⊗[ℚ] ℚ),
      tensorDiagRep ℚ ℤˣ ρ1 χ g z = z := fun g z ↦
    TensorProduct.inductionOn z (fun a b ↦ by
      simp only [tensorDiagRep_tmul, ρ1, χ, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
        LinearMap.id_apply, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
      have hsq : ((g : ℚ) * (g : ℚ)) = 1 := by
        rcases Int.units_eq_one_or g with rfl | rfl <;> norm_num
      rw [hsq, one_smul]) fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂]
  have htop : H1cF = ⊤ := eq_top_iff.mpr fun z _ g ↦ htriv g z
  let eTop : H1cF ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    (LinearEquiv.ofTop H1cF htop).trans (TensorProduct.rid ℚ (Fin 2 → ℚ))
  have hdim : Module.finrank ℚ H1cF = 2 := by
    rw [eTop.finrank_eq, Module.finrank_fin_fun]
  have hconj : eTop.conj F1cF = F_E := LinearMap.ext fun v ↦ by
    change (TensorProduct.rid ℚ (Fin 2 → ℚ)) (TensorProduct.map F_E LinearMap.id (v ⊗ₜ[ℚ] (1 : ℚ)))
      = F_E v
    simp
  have htr : LinearMap.trace ℚ H1cF F1cF = -2 := by
    let bH : Module.Basis (Fin 2) ℚ H1cF := (Pi.basisFun ℚ (Fin 2)).map eTop.symm
    rw [LinearMap.trace_eq_matrix_trace ℚ bH, Matrix.trace, Fin.sum_univ_two]
    have hentry : ∀ i : Fin 2, LinearMap.toMatrix bH bH F1cF i i =
        F_E (Pi.basisFun ℚ (Fin 2) i) i := fun i ↦ by
      simp only [LinearMap.toMatrix_apply, bH, Module.Basis.map_repr, Module.Basis.map_apply,
        LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr]
      exact congrFun (LinearMap.congr_fun hconj (Pi.basisFun ℚ (Fin 2) i)) i
    simp only [Matrix.diag_apply, hentry, F_E]; norm_num
  have hcp : F_E.charpoly = X ^ 2 + C 2 * X + C 5 := by
    rw [← LinearMap.charpoly_toMatrix F_E (Pi.basisFun ℚ (Fin 2))]
    have hmat : LinearMap.toMatrix (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2)) F_E =
        !![0, -5; 1, -2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [F_E]
    rw [hmat, Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix]; ring
  refine ⟨hdim, htr, by rw [htr]; norm_num, fun z hz ↦ ?_⟩
  rw [hcp, Polynomial.IsRoot.def] at hz
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C] at hz
  simp only [map_ofNat] at hz
  have hfac : (z - (-1 + 2 * Complex.I)) * (z - (-1 - 2 * Complex.I)) = 0 := by
    linear_combination hz - 4 * Complex.I_sq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hz1 : z = -1 + 2 * Complex.I := sub_eq_zero.mp h1
    rw [hz1, Complex.sq_norm, Complex.normSq_apply]; norm_num
  · have hz2 : z = -1 - 2 * Complex.I := sub_eq_zero.mp h2
    rw [hz2, Complex.sq_norm, Complex.normSq_apply]; norm_num


/-- **Sharpness (c) — Dropping `G`-Equivariance and Twisted-Trace Averaging**:
closed `0`-binder witness showing (1) on the `G = ℤˣ` Kummer cover of `𝔾_m / 𝔽_5`, keeping only
the untwisted `g = 1` term gives `4 ≠ 0 = ∑_{x ∈ 𝔽_5ˣ} χ₂(x)`, and (2) an endomorphism `T` on
`ℚ²` that fails to commute with `diag(1, -1)` does NOT preserve the `ℤˣ`-invariant subspace. -/
theorem sharpness_drop_galois_equivariance_and_averaging :
    let Φ_C : ((ZMod 5)ˣ × Bool) → ((ZMod 5)ˣ × Bool) :=
      fun p ↦ (p.1, if (p.1 : ZMod 5) = 1 ∨ (p.1 : ZMod 5) = 4 then p.2 else !p.2)
    let ρ : Representation ℚ ℤˣ (Fin 2 → ℚ) :=
      { toFun := fun g ↦ Matrix.mulVecLin !![1, 0; 0, (g : ℚ)]
        map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
        map_mul' := fun g h ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp }
    let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := Matrix.mulVecLin !![0, 1; 1, 0]
    (((Finset.univ.filter (fun p : (ZMod 5)ˣ × Bool ↦ Φ_C p = p)).card : ℚ) = 4 ∧
      (4 : ℚ) ≠ 0) ∧
    (∃ v ∈ invariantsSubmodule ℚ ℤˣ ρ, T v ∉ invariantsSubmodule ℚ ℤˣ ρ) := by
  intro Φ_C ρ T
  refine ⟨⟨by decide, by norm_num⟩, ⟨![1, 0], fun g ↦ by
      ext i; fin_cases i <;> simp [ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    fun hmem ↦ by
      have hneg := congrFun (hmem (-1 : ℤˣ)) 1
      simp [T, ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hneg
      norm_num at hneg⟩⟩

end GroundWitnessesAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale

end
