/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly.TwistedFrickeAction
public import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist

import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.Fricke.Involution
import TauCeti.NumberTheory.ModularForms.Newforms.Associated
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification
import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.Twist.Hecke

/-!
# Asymmetric Central Approximate Functional Equation for Primitive Twists

Under strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module
builds on `TwistedFrickeAction` to establish:

1. **Incomplete-Gamma Exponential Weight**:
   defines $W_j(x) = e^{-x}\sum_{r=0}^{j-1} x^r/r!$ together with its nonnegativity, upper bound
   $W_j(x) \le 1$, near-zero estimate $|W_j(x) - 1| \le x$, and exponential decay
   $W_j(x) \le 2^j e^{-x/2}$.
2. **General Asymmetric Central AFE**:
   for any even weight $k = 2 j \ge 2$, level $L \ge 1$, cusp form $F \in S_k(\Gamma_1(L))$, and
   arbitrary split parameter $Y > 0$, proves the asymmetric central approximate functional equation
   expressing $L(F, j)$ in terms of the $q$-expansions of $F$ and $\mathcal{W}_L(F)$.
3. **Ramified Newform Twist Identification & Central AFE**:
   uses the exact twisted Fricke identity (`normalizedFricke_cuspForm_twist_eq`) together with
   Atkin--Lehner--Li bad-prime classification to prove unconditionally that for any newform $f$ of
   level $N$, prime $p$, $m \ge \max(2, v_p(N) + 1)$, and primitive $\psi \bmod p^m$, the naive
   twist $f \otimes \psi$ of level $L = \mathrm{ordCompl}[p](N) \cdot p^{2 m}$ equals the
   primitive twist `f.primitiveTwist ψ` as a cusp form on $\mathbb{H}$, and deduces Rohrlich's
   asymmetric central approximate functional equation for $L(f \otimes \psi, j)$ (Rohrlich 1984,
   *Invent. Math.* **75**, 409--423, §2).

## Main declarations

* `centralExpWeight`
* `centralExpWeight_nonneg`
* `centralExpWeight_le_one`
* `abs_centralExpWeight_sub_one_le`
* `centralExpWeight_le_two_pow_mul_exp`
* `cuspForm_central_afe`
* `newform_primitiveTwist_central_afe`
-/

public section
noncomputable section

open Complex CongruenceSubgroup DirichletCharacter Filter HeckeRing.GL2 Matrix
open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup MeasureTheory ModularForm
open TauCeti UpperHalfPlane ZMod
open scoped BigOperators MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly

private lemma ordCompl_mul_ordProj_eq (p N : ℕ) :
    N = ordCompl[p] N * p ^ N.factorization p := by
  rw [mul_comm]
  exact (Nat.ordProj_mul_ordCompl_eq_self N p).symm

/-! ### 3. Incomplete-Gamma Exponential Weight and Asymmetric Central AFE -/

section CentralWeightAndAFE

/-- The incomplete-Gamma exponential weight $W_j(x) = e^{-x}\sum_{r=0}^{j-1} x^r/r!$,
matching the tail Mellin integral $\int_Y^\infty t^{j-1} e^{-\alpha t}\,dt =
\frac{(j-1)!}{\alpha^j} W_j(\alpha Y)$ for $j \ge 1$. -/
@[expose] noncomputable def centralExpWeight (j : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ r ∈ Finset.range j, x ^ r / (Nat.factorial r : ℝ)

/-- Nonnegativity of `centralExpWeight j x` for $x \ge 0$. -/
theorem centralExpWeight_nonneg (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ centralExpWeight j x :=
  mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Upper bound `centralExpWeight j x ≤ 1` for all $j \in \mathbb{N}$ and $x \ge 0$. -/
theorem centralExpWeight_le_one (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    centralExpWeight j x ≤ 1 := by
  dsimp only [centralExpWeight]
  have hsum : ∑ r ∈ Finset.range j, x ^ r / (Nat.factorial r : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx j
  calc Real.exp (-x) * ∑ r ∈ Finset.range j, x ^ r / (Nat.factorial r : ℝ)
      ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Near-zero approximation `|centralExpWeight j x - 1| ≤ x` for $j \ge 1$ and $x \ge 0$. -/
theorem abs_centralExpWeight_sub_one_le {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    |centralExpWeight j x - 1| ≤ x := by
  have hle1 := centralExpWeight_le_one j hx
  have hge_exp : Real.exp (-x) ≤ centralExpWeight j x := by
    dsimp only [centralExpWeight]
    have hsum1 : (1 : ℝ) ≤ ∑ r ∈ Finset.range j, x ^ r / (Nat.factorial r : ℝ) := by
      have h0 : (0 : ℕ) ∈ Finset.range j := Finset.mem_range.mpr hj
      have hterm := Finset.single_le_sum (f := fun r ↦ x ^ r / (Nat.factorial r : ℝ))
        (fun _ _ ↦ by positivity) h0
      simpa using hterm
    calc Real.exp (-x) = Real.exp (-x) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-x) * ∑ r ∈ Finset.range j, x ^ r / (Nat.factorial r : ℝ) :=
          mul_le_mul_of_nonneg_left hsum1 (Real.exp_pos _).le
  have hexp_lb : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Super-exponential tail bound `centralExpWeight j x ≤ 2 ^ j * Real.exp (-x / 2)` for
$x \ge 0$. -/
theorem centralExpWeight_le_two_pow_mul_exp (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    centralExpWeight j x ≤ (2 : ℝ) ^ j * Real.exp (-x / 2) := by
  dsimp only [centralExpWeight]
  have hsum : ∑ r ∈ Finset.range j, x ^ r / (Nat.factorial r : ℝ) ≤
      (2 : ℝ) ^ j * Real.exp (x / 2) := by
    calc ∑ r ∈ Finset.range j, x ^ r / (Nat.factorial r : ℝ)
        = ∑ r ∈ Finset.range j, (2 : ℝ) ^ r * ((x / 2) ^ r / (Nat.factorial r : ℝ)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [div_pow, ← mul_div_assoc,
              mul_div_cancel₀ _ (pow_ne_zero r (by norm_num : (2 : ℝ) ≠ 0))]
      _ ≤ ∑ r ∈ Finset.range j, (2 : ℝ) ^ j * ((x / 2) ^ r / (Nat.factorial r : ℝ)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hr).le) (by positivity)
      _ = (2 : ℝ) ^ j * ∑ r ∈ Finset.range j, (x / 2) ^ r / (Nat.factorial r : ℝ) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ j * Real.exp (x / 2) :=
            mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) j) (by positivity)
  calc Real.exp (-x) * ∑ r ∈ Finset.range j, x ^ r / (Nat.factorial r : ℝ)
      ≤ Real.exp (-x) * ((2 : ℝ) ^ j * Real.exp (x / 2)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = (2 : ℝ) ^ j * (Real.exp (-x) * Real.exp (x / 2)) := by ring
    _ = (2 : ℝ) ^ j * Real.exp (-x / 2) := by
        rw [← Real.exp_add]
        congr 2; ring

private lemma integral_and_integrableOn_Ioi_pow_mul_exp_neg (r : ℕ) {α Y : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ r * Real.exp (-(α * t))) (Set.Ioi Y) ∧
      ∫ t in Set.Ioi Y, t ^ r * Real.exp (-(α * t)) =
        (Nat.factorial r : ℝ) / α ^ (r + 1) * centralExpWeight (r + 1) (α * Y) := by
  let F : ℝ → ℝ := fun t ↦
    -((Nat.factorial r : ℝ) / α ^ (r + 1)) * centralExpWeight (r + 1) (α * t)
  have hderiv : ∀ t : ℝ, HasDerivAt F (t ^ r * Real.exp (-(α * t))) t := fun t ↦ by
    let S : ℝ → ℝ := fun u ↦ ∑ i ∈ Finset.range (r + 1), (α * u) ^ i / (Nat.factorial i : ℝ)
    have hS : HasDerivAt S (α * ∑ i ∈ Finset.range r, (α * t) ^ i / (Nat.factorial i : ℝ)) t := by
      have hterm : ∀ i ∈ Finset.range (r + 1),
          HasDerivAt (fun u : ℝ ↦ (α * u) ^ i / (Nat.factorial i : ℝ))
            (if i = 0 then 0 else α * ((α * t) ^ (i - 1) / (Nat.factorial (i - 1) : ℝ))) t := by
        intro i _
        rcases i with _ | i
        · simpa using hasDerivAt_const t (1 : ℝ)
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hd : HasDerivAt (fun u : ℝ ↦ (α * u) ^ (i + 1))
              (((i + 1 : ℕ) : ℝ) * (α * t) ^ i * α) t := by
            convert ((hasDerivAt_id t).const_mul α).pow (i + 1) using 1
            · funext u; simp
            · simp
          convert hd.div_const (Nat.factorial (i + 1) : ℝ) using 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
          have hif : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
          field_simp [hi1, hif]
      have hsum := HasDerivAt.fun_sum hterm
      convert hsum using 1
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(α * u))) (-α * Real.exp (-(α * t))) t := by
      have h1 := (((hasDerivAt_id t).const_mul α).neg).exp
      simpa [mul_comm] using h1
    have hW : HasDerivAt (fun u : ℝ ↦ centralExpWeight (r + 1) (α * u))
        (-α * Real.exp (-(α * t)) * ((α * t) ^ r / (Nat.factorial r : ℝ))) t := by
      have hW_eq : (fun u : ℝ ↦ centralExpWeight (r + 1) (α * u)) =
          fun u : ℝ ↦ Real.exp (-(α * u)) * S u := rfl
      rw [hW_eq]
      convert hexp.mul hS using 1
      dsimp only [S]
      rw [Finset.sum_range_succ]
      ring
    convert hW.const_mul (-((Nat.factorial r : ℝ) / α ^ (r + 1))) using 1
    have hrf : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [mul_pow, pow_succ]
    field_simp [hα.ne', hrf]
  have htend : Tendsto F atTop (𝓝 0) := by
    have hterm_lim : ∀ i : ℕ, Tendsto (fun t : ℝ ↦
        (α ^ i / (Nat.factorial i : ℝ)) * (t ^ i * Real.exp (-(α * t)))) atTop (𝓝 0) := fun i ↦ by
      have hlim : Tendsto (fun t : ℝ ↦ t ^ i * Real.exp (-(α * t))) atTop (𝓝 0) := by
        have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp
          (tendsto_id.const_mul_atTop hα)
        have h1 : Tendsto (fun t : ℝ ↦ (α ^ i)⁻¹ * ((α * t) ^ i * Real.exp (-(α * t))))
            atTop (𝓝 ((α ^ i)⁻¹ * 0)) := hcomp.const_mul (α ^ i)⁻¹
        rw [mul_zero] at h1
        refine h1.congr fun t ↦ ?_
        rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero i hα.ne')]
      simpa [mul_zero] using hlim.const_mul (α ^ i / (Nat.factorial i : ℝ))
    have hsum0 : Tendsto (fun t : ℝ ↦
        ∑ i ∈ Finset.range (r + 1),
          (α ^ i / (Nat.factorial i : ℝ)) * (t ^ i * Real.exp (-(α * t)))) atTop (𝓝 0) := by
      classical
      induction (Finset.range (r + 1)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hadd := (hterm_lim a).add ih
        rw [add_zero] at hadd
        exact hadd.congr fun t ↦ (Finset.sum_insert ha).symm
    have hF_eq : F = fun t : ℝ ↦ -((Nat.factorial r : ℝ) / α ^ (r + 1)) *
        ∑ i ∈ Finset.range (r + 1),
          (α ^ i / (Nat.factorial i : ℝ)) * (t ^ i * Real.exp (-(α * t))) := by
      funext t
      dsimp only [F, centralExpWeight]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow]; ring
    rw [hF_eq]
    simpa [mul_zero] using hsum0.const_mul (-((Nat.factorial r : ℝ) / α ^ (r + 1)))
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ r * Real.exp (-(α * t))) (Set.Ioi Y) := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ r * Real.exp (-(α * t))) :=
      (continuous_pow r).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
    have hnn : ∀ t ∈ Set.Ioi (max Y 0), 0 ≤ t ^ r * Real.exp (-(α * t)) := fun t ht ↦
      mul_nonneg (pow_nonneg (le_trans (le_max_right Y 0) ht.le) r) (Real.exp_pos _).le
    have hI1 : IntegrableOn (fun t : ℝ ↦ t ^ r * Real.exp (-(α * t))) (Set.Ioi (max Y 0)) :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg (g := F)
        (hderiv (max Y 0)).continuousAt.continuousWithinAt
        (fun t _ ↦ hderiv t) hnn htend
    have hI2 : IntegrableOn (fun t : ℝ ↦ t ^ r * Real.exp (-(α * t))) (Set.Ioc Y (max Y 0)) :=
      hcont.integrableOn_Ioc
    have hunion : Set.Ioi Y = Set.Ioc Y (max Y 0) ∪ Set.Ioi (max Y 0) :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_max_left Y 0)).symm
    rw [hunion]
    exact hI2.union hI1
  refine ⟨hint, ?_⟩
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hderiv t) hint htend
  rw [hres, zero_sub]
  dsimp only [F]
  ring

private lemma cuspForm_qExpansion_poly_bound {L : ℕ} [NeZero L] {k : ℕ}
    (H : CuspForm ((Gamma1 L).map (mapGL ℝ)) (k : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(qExpansion 1 H).coeff n‖ ≤ C * (n : ℝ) ^ k := by
  have hO := ModularFormClass.qExpansion_isBigO (Int.natCast_nonneg k) H
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hO
  obtain ⟨C₀, hC₀⟩ := hO.bound
  rw [Filter.eventually_atTop] at hC₀
  obtain ⟨N₀, hN₀⟩ := hC₀
  let C_small : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, by simp⟩ fun n ↦
    ‖(qExpansion 1 H).coeff n‖
  refine ⟨max (max C₀ C_small) 0 + 1, by positivity, fun n hn ↦ ?_⟩
  have hC_ge0 : C₀ ≤ max (max C₀ C_small) 0 + 1 := by
    linarith [le_max_left C₀ C_small, le_max_left (max C₀ C_small) 0]
  have hC_geS : C_small ≤ max (max C₀ C_small) 0 + 1 := by
    linarith [le_max_right C₀ C_small, le_max_left (max C₀ C_small) 0]
  have hC_pos : 0 < max (max C₀ C_small) 0 + 1 := by positivity
  by_cases hbig : N₀ ≤ n
  · have h1 := hN₀ n hbig
    rw [Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg n) _), zpow_natCast] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hC_ge0 (by positivity))
  · have hlt : n < N₀ + 1 := by omega
    have hle : ‖(qExpansion 1 H).coeff n‖ ≤ C_small :=
      Finset.le_sup' (f := fun m ↦ ‖(qExpansion 1 H).coeff m‖) (Finset.mem_range.mpr hlt)
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ (mod_cast hn)
    calc ‖(qExpansion 1 H).coeff n‖ ≤ C_small * 1 := by linarith
      _ ≤ (max (max C₀ C_small) 0 + 1) * (n : ℝ) ^ k :=
          mul_le_mul hC_geS hpow zero_le_one hC_pos.le

private lemma cuspForm_mellin_tail_integrableOn_and_eq_tsum {L : ℕ} [NeZero L] {k j : ℕ}
    (hj : 1 ≤ j) (H : CuspForm ((Gamma1 L).map (mapGL ℝ)) (k : ℤ)) {Y : ℝ} (hY : 0 < Y) :
    IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ ((j : ℂ) - 1)) •
        UpperHalfPlane.resToImagAxis (H : ℍ → ℂ) (t / Real.sqrt L)) (Set.Ioi Y) ∧
      ∫ t in Set.Ioi Y, ((t : ℂ) ^ ((j : ℂ) - 1)) •
          UpperHalfPlane.resToImagAxis (H : ℍ → ℂ) (t / Real.sqrt L) =
        ((Real.sqrt L : ℂ) ^ j * ((j - 1).factorial : ℂ) / (2 * (Real.pi : ℂ)) ^ j) *
          ∑' n : ℕ, (qExpansion 1 H).coeff n / ((n : ℂ) ^ j) *
            (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ) := by
  have hL_pos : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos L))
  have h2π_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have ha0 : (qExpansion 1 H).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero H one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map L)
  obtain ⟨CH, hCH_pos, hCH⟩ := cuspForm_qExpansion_poly_bound H
  let c : ℝ := 2 * Real.pi / Real.sqrt L
  have hc_pos : 0 < c := div_pos h2π_pos hL_pos
  let f_n : ℕ → ℝ → ℂ := fun n t ↦
    ((t : ℂ) ^ ((j : ℂ) - 1)) * ((qExpansion 1 H).coeff n *
      (Real.exp (-(c * (n : ℝ) * t)) : ℂ))
  have hterm_int : ∀ n : ℕ,
      ∫ t in Set.Ioi Y, f_n n t =
        ((Real.sqrt L : ℂ) ^ j * ((j - 1).factorial : ℂ) / (2 * (Real.pi : ℂ)) ^ j) *
          ((qExpansion 1 H).coeff n / ((n : ℂ) ^ j) *
            (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ)) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f_n, ha0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hα_pos : 0 < c * (n : ℝ) := mul_pos hc_pos hn_pos
      have hcongr : ∀ t ∈ Set.Ioi Y, f_n n t =
          (qExpansion 1 H).coeff n * ((t ^ (j - 1) * Real.exp (-(c * (n : ℝ) * t)) : ℝ) : ℂ) := by
        intro t _ht
        dsimp only [f_n]
        have hpow : (t : ℂ) ^ ((j : ℂ) - 1) = ((t ^ (j - 1) : ℝ) : ℂ) := by
          rw [show (j : ℂ) - 1 = (((j - 1 : ℕ) : ℂ)) by
            rw [Nat.cast_sub hj, Nat.cast_one], Complex.cpow_natCast, Complex.ofReal_pow]
        rw [hpow, Complex.ofReal_mul]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
        show (∫ a in Set.Ioi Y, ((a ^ (j - 1) * Real.exp (-(c * (n : ℝ) * a)) : ℝ) : ℂ)) =
          ((∫ a in Set.Ioi Y, a ^ (j - 1) * Real.exp (-(c * (n : ℝ) * a)) : ℝ) : ℂ) from
            integral_ofReal,
        (integral_and_integrableOn_Ioi_pow_mul_exp_neg (j - 1) hα_pos).2,
        Nat.sub_add_cancel hj]
      have hcY : c * (n : ℝ) * Y = 2 * Real.pi * (n : ℝ) * Y / Real.sqrt L := by
        dsimp only [c]; ring
      rw [hcY, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_pow, Complex.ofReal_mul]
      have hcnC : (c : ℂ) * (n : ℂ) = 2 * (Real.pi : ℂ) * (n : ℂ) / (Real.sqrt L : ℂ) := by
        dsimp only [c]; push_cast; ring
      rw [Complex.ofReal_natCast, hcnC]
      have h2πC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2π_pos.ne'
      have hLC : (Real.sqrt L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [div_pow, mul_pow]
      field_simp [h2πC, hLC, hnC]
  have hpoint : ∀ t ∈ Set.Ioi Y,
      HasSum (fun n : ℕ ↦ f_n n t)
        (((t : ℂ) ^ ((j : ℂ) - 1)) •
          UpperHalfPlane.resToImagAxis (H : ℍ → ℂ) (t / Real.sqrt L)) := fun t ht ↦ by
    have ht_pos : 0 < t := hY.trans ht
    have htL_pos : 0 < t / Real.sqrt L := div_pos ht_pos hL_pos
    rw [UpperHalfPlane.resToImagAxis_of_pos _ htL_pos]
    let τ : ℍ := ⟨Complex.I * (t / Real.sqrt L : ℝ), by
      simp only [Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re,
        Complex.ofReal_im, one_mul, zero_mul, zero_add]
      exact htL_pos⟩
    change HasSum (fun n : ℕ ↦ f_n n t) (((t : ℂ) ^ ((j : ℂ) - 1)) • H τ)
    have hq_exp : Function.Periodic.qParam 1 (τ : ℂ) =
        (Real.exp (-(c * t)) : ℂ) := by
      rw [Function.Periodic.qParam, Complex.ofReal_exp]
      congr 1
      change 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((t / Real.sqrt L : ℝ) : ℂ)) / 1 = _
      rw [div_one, show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((t / Real.sqrt L : ℝ) : ℂ)) =
        (Complex.I * Complex.I) * (2 * (Real.pi : ℂ) * ((t / Real.sqrt L : ℝ) : ℂ)) by ring,
        Complex.I_mul_I]
      dsimp only [c]
      push_cast; ring
    have hhas := (ModularForm.hasSum_qExpansion H one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map L) τ).mul_left ((t : ℂ) ^ ((j : ℂ) - 1))
    rw [smul_eq_mul]
    refine hhas.congr_fun fun n ↦ ?_
    dsimp only [f_n]
    rw [hq_exp, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
      show (n : ℝ) * -(c * t) = -(c * (n : ℝ) * t) by ring]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f_n n) (volume.restrict (Set.Ioi Y)) := fun n ↦ by
    have hcont : ContinuousOn (f_n n) (Set.Ioi Y) := by
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const
          fun t ht ↦ Or.inl (by simp [hY.trans ht])
      · exact continuousOn_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg)).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  let g_val : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else
      ‖(qExpansion 1 H).coeff n‖ *
        ((Nat.factorial (j - 1) : ℝ) / (c * (n : ℝ)) ^ j *
          centralExpWeight j (c * (n : ℝ) * Y))
  have hlin_eq : ∀ n : ℕ, ∫⁻ t in Set.Ioi Y, ‖f_n n t‖ₑ = ENNReal.ofReal (g_val n) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f_n, g_val, ha0]
    · simp only [g_val, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hα_pos : 0 < c * (n : ℝ) := mul_pos hc_pos hn_pos
      have hfn_norm : ∀ t ∈ Set.Ioi Y,
          ‖f_n n t‖ₑ = ENNReal.ofReal
            (‖(qExpansion 1 H).coeff n‖ * (t ^ (j - 1) * Real.exp (-(c * (n : ℝ) * t)))) := by
        intro t ht
        have ht_pos : 0 < t := hY.trans ht
        rw [← ofReal_norm]
        congr 1
        dsimp only [f_n]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
          show ((j : ℂ) - 1).re = ((j - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hj]; simp,
          Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hfn_norm]
      have ⟨hint_r, hval_r⟩ := integral_and_integrableOn_Ioi_pow_mul_exp_neg (j - 1) (Y := Y) hα_pos
      rw [Nat.sub_add_cancel hj] at hval_r
      have hnn_ae : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi Y))]
          fun t : ℝ ↦
            ‖(qExpansion 1 H).coeff n‖ * (t ^ (j - 1) * Real.exp (-(c * (n : ℝ) * t))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := hY.trans ht
        positivity
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint_r.const_mul _) hnn_ae,
        MeasureTheory.integral_const_mul, hval_r]
  have hg_nn : ∀ n : ℕ, 0 ≤ g_val n := fun n ↦ by
    dsimp only [g_val]
    split_ifs with hn
    · exact le_rfl
    · have _hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity)
        (centralExpWeight_nonneg j (by positivity)))
  have hg_summable : Summable g_val := by
    set r : ℝ := Real.exp (-(c * Y / 2))
    have hr_nn : 0 ≤ r := (Real.exp_pos _).le
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos hc_pos hY])
    have hr_norm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr_nn]; exact hr_lt
    have hdom_base : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one k hr_norm
    have hdom : Summable fun n : ℕ ↦
        (CH * ((Nat.factorial (j - 1) : ℝ) / c ^ j) * (2 : ℝ) ^ j) * ((n : ℝ) ^ k * r ^ n) :=
      hdom_base.mul_left _
    refine Summable.of_nonneg_of_le hg_nn (fun n ↦ ?_) hdom
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [g_val, ↓reduceIte]; positivity
    · simp only [g_val, hn, ↓reduceIte]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn1
      have ha_bd := hCH n hn1
      have hW_bd := centralExpWeight_le_two_pow_mul_exp j (x := c * (n : ℝ) * Y) (by positivity)
      have hcn_le : (Nat.factorial (j - 1) : ℝ) / (c * (n : ℝ)) ^ j ≤
          (Nat.factorial (j - 1) : ℝ) / c ^ j := by
        gcongr
        exact le_mul_of_one_le_right hc_pos.le hn1R
      have hexp_eq : Real.exp (-(c * (n : ℝ) * Y) / 2) = r ^ n := by
        dsimp only [r]
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [hexp_eq] at hW_bd
      calc ‖(qExpansion 1 H).coeff n‖ *
            ((Nat.factorial (j - 1) : ℝ) / (c * (n : ℝ)) ^ j *
              centralExpWeight j (c * (n : ℝ) * Y))
          ≤ (CH * (n : ℝ) ^ k) *
            ((Nat.factorial (j - 1) : ℝ) / c ^ j * ((2 : ℝ) ^ j * r ^ n)) :=
            mul_le_mul ha_bd (mul_le_mul hcn_le hW_bd
              (centralExpWeight_nonneg j (by positivity)) (by positivity))
              (mul_nonneg (by positivity) (centralExpWeight_nonneg j (by positivity)))
              (by positivity)
        _ = (CH * ((Nat.factorial (j - 1) : ℝ) / c ^ j) * (2 : ℝ) ^ j) * ((n : ℝ) ^ k * r ^ n) := by
            ring
  have hlint_ne_top : (∑' n : ℕ, ∫⁻ t in Set.Ioi Y, ‖f_n n t‖ₑ) ≠ ⊤ := by
    simp_rw [hlin_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_summable]
    exact ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ hmeas n) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hpoint t ht).tendsto_sum_nat
    · rw [HasFiniteIntegral]
      calc ∫⁻ t in Set.Ioi Y, ‖((t : ℂ) ^ ((j : ℂ) - 1)) •
            UpperHalfPlane.resToImagAxis (H : ℍ → ℂ) (t / Real.sqrt L)‖ₑ
          = ∫⁻ t in Set.Ioi Y, ‖∑' n : ℕ, f_n n t‖ₑ :=
            setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [(hpoint t ht).tsum_eq]
        _ ≤ ∫⁻ t in Set.Ioi Y, ∑' n : ℕ, ‖f_n n t‖ₑ :=
            lintegral_mono fun t ↦ eNorm_tsum_le_tsum_eNorm
        _ = ∑' n : ℕ, ∫⁻ t in Set.Ioi Y, ‖f_n n t‖ₑ :=
            lintegral_tsum fun n ↦ (hmeas n).eNorm
        _ < ⊤ := hlint_ne_top.lt_top
  · rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hpoint t ht).tsum_eq.symm,
      MeasureTheory.integral_tsum hmeas hlint_ne_top]
    simp_rw [hterm_int]
    rw [tsum_mul_left]

/-- **General Asymmetric Central Approximate Functional Equation for Cusp Forms**: for every
level $L \ge 1$, even weight $k = 2 j \ge 2$, cusp form $F \in S_k(\Gamma_1(L))$, and arbitrary
split parameter $Y > 0$,
$$L(F, j) = \sum_{n=1}^\infty \frac{a_n(F)}{n^j} W_j\!\left(\frac{2\pi n Y}{\sqrt{L}}\right)
  + (-1)^j \sum_{n=1}^\infty \frac{a_n(\mathcal{W}_L F)}{n^j}
    W_j\!\left(\frac{2\pi n}{Y\sqrt{L}}\right).$$ -/
theorem cuspForm_central_afe {L : ℕ} [NeZero L] {k j : ℕ} (hkj : k = 2 * j) (hj : 1 ≤ j)
    (hk0 : 0 < (k : ℤ)) (F : CuspForm ((Gamma1 L).map (mapGL ℝ)) (k : ℤ))
    {Y : ℝ} (hY : 0 < Y) :
    ModularForm.L hk0 F (j : ℂ) =
      (∑' n : ℕ, (qExpansion 1 F).coeff n / ((n : ℂ) ^ j) *
          (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ)) +
      (-1 : ℂ) ^ j *
        (∑' n : ℕ, (qExpansion 1 (TauCeti.normalizedFrickeOperatorCusp (k : ℤ) F)).coeff n /
            ((n : ℂ) ^ j) *
          (centralExpWeight j (2 * Real.pi * (n : ℝ) / (Y * Real.sqrt L)) : ℂ)) := by
  let G := TauCeti.normalizedFrickeOperatorCusp (k : ℤ) F
  let A : ℝ → ℂ := fun t ↦ UpperHalfPlane.resToImagAxis (F : ℍ → ℂ) (t / Real.sqrt L)
  let B : ℝ → ℂ := fun t ↦ UpperHalfPlane.resToImagAxis (G : ℍ → ℂ) (t / Real.sqrt L)
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  have hL_pos : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos L))
  have hAB : ∀ {t : ℝ}, 0 < t →
      A t = (Complex.I ^ (k : ℤ) * (t : ℂ) ^ (-(k : ℂ))) • B t⁻¹ := fun {t} ht ↦ by
    have hL_ne : (Real.sqrt L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hG_coe : (G : ℍ → ℂ) = TauCeti.atkinLehnerNormalizer L (k : ℤ) •
        ((F : ℍ → ℂ) ∣[(k : ℤ)] TauCeti.frickeGL ℝ L) :=
      TauCeti.coe_normalizedFrickeOperatorCusp (k : ℤ) F
    have hB_inv : B t⁻¹ = (Real.sqrt L : ℂ) ^ (2 - (k : ℤ)) *
        ((Real.sqrt L : ℂ) ^ ((k : ℤ) - 2) * Complex.I ^ (-(k : ℤ)) *
          ((t⁻¹ : ℝ) : ℂ) ^ (-(k : ℤ)) * A t) := by
      dsimp only [A, B]
      rw [hG_coe, congrFun (UpperHalfPlane.resToImagAxis_smul _ _) _, Pi.smul_apply,
        TauCeti.atkinLehnerNormalizer_def, UpperHalfPlane.resToImagAxis_slash_frickeGL (F : ℍ → ℂ),
        one_div, inv_inv, smul_eq_mul]
    have ht_inv : ((t⁻¹ : ℝ) : ℂ) ^ (-(k : ℤ)) = (t : ℂ) ^ (k : ℤ) := by
      rw [Complex.ofReal_inv, _root_.inv_zpow, _root_.zpow_neg, inv_inv]
    rw [hB_inv, ht_inv, smul_eq_mul]
    have hcancel_L : (Real.sqrt L : ℂ) ^ (2 - (k : ℤ)) * (Real.sqrt L : ℂ) ^ ((k : ℤ) - 2) = 1 := by
      rw [← zpow_add₀ hL_ne, show (2 - (k : ℤ)) + ((k : ℤ) - 2) = 0 by ring, zpow_zero]
    have hcancel_I : Complex.I ^ (k : ℤ) * Complex.I ^ (-(k : ℤ)) = 1 := by
      rw [← zpow_add₀ Complex.I_ne_zero, add_neg_cancel, zpow_zero]
    have hcancel_t : (t : ℂ) ^ (-(k : ℂ)) * (t : ℂ) ^ (k : ℤ) = 1 := by
      rw [Complex.cpow_neg, Complex.cpow_natCast, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero k ht_ne)]
    calc A t = 1 * 1 * 1 * A t := by ring
      _ = ((Real.sqrt L : ℂ) ^ (2 - (k : ℤ)) * (Real.sqrt L : ℂ) ^ ((k : ℤ) - 2)) *
            (Complex.I ^ (k : ℤ) * Complex.I ^ (-(k : ℤ))) *
            ((t : ℂ) ^ (-(k : ℂ)) * (t : ℂ) ^ (k : ℤ)) * A t := by
            rw [hcancel_L, hcancel_I, hcancel_t]
      _ = _ := by ring
  obtain ⟨hInt_hi, hVal_hi⟩ := cuspForm_mellin_tail_integrableOn_and_eq_tsum hj F hY
  obtain ⟨hInt_B, hVal_B⟩ := cuspForm_mellin_tail_integrableOn_and_eq_tsum hj G hYinv
  have hB_Ici_int : MellinConvergent ((Set.Ici Y⁻¹).indicator B) (j : ℂ) := by
    rw [MellinConvergent]
    have hae : (fun t : ℝ ↦ (t : ℂ) ^ ((j : ℂ) - 1) • (Set.Ici Y⁻¹).indicator B t) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))]
        (Set.Ioi Y⁻¹).indicator (fun t : ℝ ↦ (t : ℂ) ^ ((j : ℂ) - 1) • B t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (MeasureTheory.Ioi_ae_eq_Ici (a := Y⁻¹))] with t _ ht_ae
      by_cases hmem : t ∈ Set.Ioi Y⁻¹
      · have hmem' : t ∈ Set.Ici Y⁻¹ := Set.Ioi_subset_Ici_self hmem
        simp [hmem, hmem']
      · have hnot' : t ∉ Set.Ici Y⁻¹ := fun h ↦ hmem (ht_ae.mpr h)
        simp [hmem, hnot']
    refine (Integrable.congr ?_ hae.symm)
    rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hYinv.le)]
    exact hInt_B
  have hA_Ioc_ind : ∀ t ∈ Set.Ioi (0 : ℝ),
      (Set.Ioc (0 : ℝ) Y).indicator A t =
        Complex.I ^ (k : ℤ) • ((t : ℂ) ^ (-(k : ℂ)) • ((Set.Ici Y⁻¹).indicator B) t⁻¹) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hiff : t ∈ Set.Ioc (0 : ℝ) Y ↔ t⁻¹ ∈ Set.Ici Y⁻¹ := by
      simp only [Set.mem_Ioc, Set.mem_Ici, ht_pos, true_and]
      exact (inv_le_inv₀ hY ht_pos).symm
    by_cases hmem : t ∈ Set.Ioc (0 : ℝ) Y
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem), hAB ht_pos, smul_smul]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem),
        smul_zero, smul_zero]
  have hInt_lo : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((j : ℂ) - 1) • A t) (Set.Ioc (0 : ℝ) Y) := by
    have hconv1 : MellinConvergent (fun t ↦ ((Set.Ici Y⁻¹).indicator B) t⁻¹) (-(j : ℂ)) := by
      have h1 : MellinConvergent (fun t : ℝ ↦ ((Set.Ici Y⁻¹).indicator B) (t ^ (-1 : ℝ)))
          (-(j : ℂ)) := by
        rw [MellinConvergent.comp_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
        simpa using hB_Ici_int
      exact h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
        dsimp only; rw [Real.rpow_neg_one])
    have hconv2 : MellinConvergent
        (fun t ↦ (t : ℂ) ^ (-(k : ℂ)) • ((Set.Ici Y⁻¹).indicator B) t⁻¹) (j : ℂ) := by
      rw [MellinConvergent.cpow_smul]
      have hexp : (j : ℂ) + -(k : ℂ) = -(j : ℂ) := by
        rw [hkj]; push_cast; ring
      rwa [hexp]
    have hconv3 : MellinConvergent
        (fun t ↦ Complex.I ^ (k : ℤ) • ((t : ℂ) ^ (-(k : ℂ)) • ((Set.Ici Y⁻¹).indicator B) t⁻¹))
        (j : ℂ) :=
      hconv2.const_smul _
    have hconv_ind : MellinConvergent ((Set.Ioc (0 : ℝ) Y).indicator A) (j : ℂ) := by
      refine hconv3.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact congrArg (((t : ℂ) ^ ((j : ℂ) - 1)) • ·) (hA_Ioc_ind t ht).symm
    have h1 : IntegrableOn
        ((Set.Ioc (0 : ℝ) Y).indicator fun t : ℝ ↦ (t : ℂ) ^ ((j : ℂ) - 1) • A t)
        (Set.Ioi (0 : ℝ)) := by
      refine hconv_ind.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
      by_cases hmem : t ∈ Set.Ioc (0 : ℝ) Y <;> simp [hmem]
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self] at h1
    exact h1
  have hIoc_eq : ∫ t in Set.Ioc (0 : ℝ) Y, (t : ℂ) ^ ((j : ℂ) - 1) • A t =
      Complex.I ^ (k : ℤ) * ∫ u in Set.Ioi Y⁻¹, (u : ℂ) ^ ((j : ℂ) - 1) • B u := by
    have h1 : ∫ t in Set.Ioc (0 : ℝ) Y, (t : ℂ) ^ ((j : ℂ) - 1) • A t =
        mellin ((Set.Ioc (0 : ℝ) Y).indicator A) (j : ℂ) := by
      rw [mellin]
      conv_lhs =>
        rw [← Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
          ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        by_cases hmem : t ∈ Set.Ioc (0 : ℝ) Y <;> simp [hmem]
    have h2 : mellin ((Set.Ioc (0 : ℝ) Y).indicator A) (j : ℂ) =
        Complex.I ^ (k : ℤ) * mellin ((Set.Ici Y⁻¹).indicator B) (j : ℂ) := by
      have hcongr : mellin ((Set.Ioc (0 : ℝ) Y).indicator A) (j : ℂ) =
          mellin (fun t ↦ Complex.I ^ (k : ℤ) •
            ((t : ℂ) ^ (-(k : ℂ)) • ((Set.Ici Y⁻¹).indicator B) t⁻¹)) (j : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hA_Ioc_ind t ht]
      rw [hcongr, mellin_const_smul, mellin_cpow_smul,
        show (j : ℂ) + -(k : ℂ) = -(j : ℂ) by rw [hkj]; push_cast; ring,
        mellin_comp_inv, neg_neg, smul_eq_mul]
    have h3 : mellin ((Set.Ici Y⁻¹).indicator B) (j : ℂ) =
        ∫ u in Set.Ioi Y⁻¹, (u : ℂ) ^ ((j : ℂ) - 1) • B u := by
      rw [mellin]
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((j : ℂ) - 1) • (Set.Ici Y⁻¹).indicator B t =
          ∫ t in Set.Ioi (0 : ℝ),
            (Set.Ici Y⁻¹).indicator (fun u : ℝ ↦ (u : ℂ) ^ ((j : ℂ) - 1) • B u) t :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          by_cases hmem : t ∈ Set.Ici Y⁻¹ <;> simp [hmem]
      rw [hcongr, MeasureTheory.setIntegral_indicator measurableSet_Ici,
        Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hYinv),
        MeasureTheory.integral_Ici_eq_integral_Ioi]
    rw [h1, h2, h3]
  have hsplit : CuspForm.frickeCompletedL F (L.toPNat (NeZero.pos L)) (j : ℂ) =
      (∫ t in Set.Ioi Y, (t : ℂ) ^ ((j : ℂ) - 1) • A t) +
        Complex.I ^ (k : ℤ) * ∫ u in Set.Ioi Y⁻¹, (u : ℂ) ^ ((j : ℂ) - 1) • B u := by
    rw [CuspForm.frickeCompletedL_apply, mellin]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) Y ∪ Set.Ioi Y :=
      (Set.Ioc_union_Ioi_eq_Ioi hY.le).symm
    change ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((j : ℂ) - 1) • A t = _
    rw [hunion, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hInt_lo hInt_hi, hIoc_eq, add_comm]
  have hLHS : CuspForm.frickeCompletedL F (L.toPNat (NeZero.pos L)) (j : ℂ) =
      ((Real.sqrt L : ℂ) ^ j * ((j - 1).factorial : ℂ) / (2 * (Real.pi : ℂ)) ^ j) *
        ModularForm.L hk0 F (j : ℂ) := by
    rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ F (L.toPNat (NeZero.pos L)) hk0 (j : ℂ)]
    have hL_cpow : (((L.toPNat (NeZero.pos L) : ℕ+) : ℕ) : ℂ) ^ ((j : ℂ) / 2) =
        (Real.sqrt L : ℂ) ^ j := by
      change (L : ℂ) ^ ((j : ℂ) / 2) = _
      rw [show (L : ℂ) = (((L : ℝ) : ℂ)) by norm_cast,
        show (j : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) * (j : ℂ) by push_cast; ring,
        Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg L), ← Real.sqrt_eq_rpow,
        Complex.cpow_natCast]
    have hΛ := ModularForm.Λ_natCast_add_one hk0 F (j - 1)
    rw [show ((j - 1 : ℕ) : ℂ) + 1 = (j : ℂ) by
      rw [Nat.cast_sub hj, Nat.cast_one]; ring, Nat.sub_add_cancel hj] at hΛ
    rw [hL_cpow, hΛ]
    ring
  have hI_pow : Complex.I ^ (k : ℤ) = (-1 : ℂ) ^ j := by
    rw [hkj, Nat.cast_mul, Nat.cast_ofNat, _root_.zpow_mul, zpow_ofNat, Complex.I_sq, zpow_natCast]
  have hpre_ne : ((Real.sqrt L : ℂ) ^ j * ((j - 1).factorial : ℂ) / (2 * (Real.pi : ℂ)) ^ j) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero j (Complex.ofReal_ne_zero.mpr hL_pos.ne'))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))))
      (pow_ne_zero j (by exact_mod_cast Real.two_pi_pos.ne'))
  rw [hLHS, hVal_hi, hVal_B, hI_pow] at hsplit
  have harg_B : ∀ n : ℕ, 2 * Real.pi * (n : ℝ) * Y⁻¹ / Real.sqrt L =
      2 * Real.pi * (n : ℝ) / (Y * Real.sqrt L) := fun n ↦ by
    field_simp [hY.ne', hL_pos.ne']
  simp_rw [harg_B] at hsplit
  refine mul_left_cancel₀ hpre_ne (hsplit.trans ?_)
  ring

private lemma scaleGL_mul_frickeGL_eq {B N' D L : ℕ} [NeZero B] [NeZero N'] [NeZero D] [NeZero L]
    (hL : B * N' * D = L) :
    scaleGL B * frickeGL ℝ L =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (B : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne B))) *
      frickeGL ℝ N' * scaleGL D := by
  have hsc : ((Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 (B : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne B))) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![(B : ℝ), 0; 0, (B : ℝ)] := by
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  apply Units.ext
  simp only [Matrix.GeneralLinearGroup.coe_mul, TauCeti.coe_scaleGL, TauCeti.coe_frickeGL, hsc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← hL]

private lemma normalizedFricke_levelRaise_eq_smul {B N' D L : ℕ} [NeZero B] [NeZero N']
    [NeZero D] [NeZero L] {k : ℤ} (hL : B * N' * D = L) (hBN' : B * N' ∣ L) (hDN' : D * N' ∣ L)
    (h : CuspForm ((Gamma1 N').map (mapGL ℝ)) k) :
    ∃ c : ℂ, normalizedFrickeOperatorCusp k
        (CuspForm.levelRaise B (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hBN') h) =
      c • CuspForm.levelRaise D (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hDN')
        (normalizedFrickeOperatorCusp k h) := by
  have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hnorm0 : atkinLehnerNormalizer N' k ≠ 0 := atkinLehnerNormalizer_ne_zero (NeZero.ne N') k
  let c : ℂ := atkinLehnerNormalizer L k * (B : ℂ) ^ (1 - k) * (B : ℂ) ^ (k - 2) *
    ((D : ℂ) ^ (1 - k) * atkinLehnerNormalizer N' k)⁻¹
  refine ⟨c, DFunLike.coe_injective ?_⟩
  have hsc : (⇑h ∣[k] Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 (B : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne B)))) =
      (B : ℂ) ^ (k - 2) • (⇑h : ℍ → ℂ) := by
    rw [ModularForm.slash_scalar, Units.val_mk0]
    simp
  have hdetL : 0 < ((frickeGL ℝ L).det : ℝ) := TauCeti.val_det_frickeGL_pos
  have hdetN' : 0 < ((frickeGL ℝ N').det : ℝ) := TauCeti.val_det_frickeGL_pos
  have hdetD : 0 < ((scaleGL D).det : ℝ) := TauCeti.val_det_scaleGL_pos
  rw [coe_normalizedFrickeOperatorCusp, CuspForm.coe_levelRaise, FunLike.coe_smul,
    CuspForm.coe_levelRaise, coe_normalizedFrickeOperatorCusp,
    ModularForm.smul_slash_of_det_pos k hdetL, ModularForm.smul_slash_of_det_pos k hdetD,
    ← SlashAction.slash_mul, scaleGL_mul_frickeGL_eq hL, SlashAction.slash_mul,
    SlashAction.slash_mul, hsc, ModularForm.smul_slash_of_det_pos k hdetN',
    ModularForm.smul_slash_of_det_pos k hdetD, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  dsimp only [c]
  have hden : (D : ℂ) ^ (1 - k) * atkinLehnerNormalizer N' k ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hD0) hnorm0
  field_simp [hden]

private lemma coe_cuspForm_twist_eq_primitiveTwist_of_ramified {p N m : ℕ} [NeZero N]
    (hp : p.Prime) (hm : max 2 (N.factorization p + 1) ≤ m) {k : ℤ} (f : Newform N k)
    [NeZero (p ^ m)] (ψ : DirichletCharacter ℂ (p ^ m)) (hψ : ψ.IsPrimitive) :
    let L := ordCompl[p] N * (p ^ m) ^ 2
    have _ : NeZero L :=
      ⟨(Nat.mul_pos (Nat.ordCompl_pos p (NeZero.ne N)) (pow_pos (pow_pos hp.pos m) 2)).ne'⟩
    ∀ (hNL : N * p ^ m ∣ L) (hML : p ^ m * p ^ m ∣ L),
      (⇑(CuspForm.twist ψ hNL hML f.toCuspForm) : ℍ → ℂ) =
        ⇑(f.primitiveTwist ψ).toCuspForm := by
  intro L hLnz hNL hML
  let N₀ := ordCompl[p] N
  let g := f.primitiveTwist ψ
  let N' := f.primitiveTwistLevel ψ
  have hN0_pos : 0 < N₀ := Nat.ordCompl_pos p (NeZero.ne N)
  have hN0_cop : Nat.Coprime N₀ p := (Nat.coprime_ordCompl hp (NeZero.ne N)).symm
  have hN'L : N' ∣ L := f.primitiveTwistLevel_dvd ψ hNL hML
  have hN0_dvd_N' : N₀ ∣ N' := by
    have hinv : N ∣ N' * (p ^ m) ^ 2 := by
      have h1 := g.primitiveTwistLevel_dvd ψ⁻¹ (L := N' * (p ^ m) ^ 2)
        (by rw [sq, ← mul_assoc]; exact dvd_mul_right _ _)
        (by rw [sq]; exact dvd_mul_left _ _)
      rwa [f.primitiveTwistLevel_primitiveTwist_inv ψ] at h1
    exact ((hN0_cop.pow_right m).pow_right 2).dvd_of_dvd_mul_right
      ((Nat.ordCompl_dvd N p).trans hinv)
  obtain ⟨q, hN'_q⟩ := hN0_dvd_N'
  have hq_dvd : q ∣ p ^ (2 * m) := by
    have hL_eq : L = N₀ * p ^ (2 * m) := by
      dsimp only [L, N₀]; rw [← pow_mul, mul_comm m 2]
    exact Nat.dvd_of_mul_dvd_mul_left hN0_pos (hN'_q ▸ hL_eq ▸ hN'L)
  obtain ⟨s, hs_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq_dvd
  have hN'_fac : N'.factorization p = s := by
    rw [hN'_q, Nat.factorization_mul hN0_pos.ne' (pow_ne_zero s hp.ne_zero), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_ordCompl hp (NeZero.ne N)), zero_add,
      hp.factorization_pow, Finsupp.single_eq_same]
  let r := 2 * m - s
  let F := CuspForm.twist ψ hNL hML f.toCuspForm
  have hpb : ∀ b : Fin (r + 1), p ^ (b : ℕ) * N' ∣ L := fun b ↦ by
    have hL_eq : L = N₀ * p ^ (2 * m) := by dsimp only [L, N₀]; rw [← pow_mul, mul_comm m 2]
    rw [hN'_q, hL_eq, mul_left_comm, ← pow_add]
    exact mul_dvd_mul_left N₀ (pow_dvd_pow p (by omega))
  let V : Fin (r + 1) → CuspForm ((Gamma1 L).map (mapGL ℝ)) k := fun b ↦
    have _ : NeZero (p ^ (b : ℕ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    CuspForm.levelRaise (p ^ (b : ℕ)) (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd (hpb b))
      g.toCuspForm
  have hF_span : F ∈ Submodule.span ℂ (Set.range V) := by
    have hmem := Newform.mem_span_levelRaise_of_comp_unitsMap_eq g hN'L
      (f.primitiveTwist_χ_comp_unitsMap ψ hN'L (dvd_of_mul_right_dvd hNL)
        (dvd_of_mul_left_dvd hML))
      (CuspForm.twist_mem_cuspFormCharSpace ψ hNL hML f.mem_charSpace)
      (fun q hq hqL ↦ by
        have hqN : q.Coprime N := hqL.coprime_dvd_right (dvd_of_mul_right_dvd hNL)
        have hqM : q.Coprime (p ^ m) := hqL.coprime_dvd_right (dvd_of_mul_left_dvd hML)
        rw [CuspForm.heckeTCuspNat_twist_eq_smul ψ hNL hML f.mem_charSpace hq hqL
          (f.heckeTCuspNat_eq_eigenvalue_smul hq hqN)]
        congr 1
        rw [← g.qExpansion_coeff_eq_eigenvalue ⟨q, hq.pos⟩ (hqL.coprime_dvd_right hN'L),
          PNat.mk_coe, f.qExpansion_coeff_primitiveTwist ψ hq hqN hqM,
          ← f.qExpansion_coeff_eq_eigenvalue ⟨q, hq.pos⟩ hqN, PNat.mk_coe])
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨d, hdnz, hdN', rfl⟩
    have hd_dvd : d ∣ p ^ r := by
      have hL_eq : L = p ^ r * N' := by
        dsimp only [L, N₀, r]; rw [hN'_q, mul_left_comm, ← pow_add, ← pow_mul, mul_comm m 2]
        congr 2; omega
      exact Nat.dvd_of_mul_dvd_mul_right (NeZero.pos N') (hL_eq ▸ hdN')
    obtain ⟨b, hb_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd
    refine ⟨⟨b, Nat.lt_succ_of_le hb_le⟩, CuspForm.ext fun τ ↦ ?_⟩
    simp [V]
  obtain ⟨cF, hcF⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hF_span
  let α : Fin (r + 1) → ℂ := fun b ↦ cF b
  have hα : ∑ b : Fin (r + 1), α b • V b = F :=
    (Finsupp.sum_fintype cF (fun i a ↦ a • V i) (fun _ ↦ zero_smul _ _)).symm.trans hcF
  have hcoeff_F : ∀ t : ℕ, t ≤ r →
      ∑ b : Fin (r + 1), α b * (if (b : ℕ) ≤ t then
        (qExpansion 1 g.toCuspForm).coeff (p ^ (t - (b : ℕ))) else 0) =
      if t = 0 then 1 else 0 := fun t ht ↦ by
    have hL1 := congrArg (CuspForm.qExpansionCoeffₗ one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map L) k (p ^ t)) hα
    rw [map_sum] at hL1
    simp only [_root_.map_smul, CuspForm.qExpansionCoeffₗ_apply, smul_eq_mul] at hL1
    have hLHS_eq : (qExpansion 1 F).coeff (p ^ t) = if t = 0 then 1 else 0 := by
      rw [CuspForm.qExpansion_twist_coeff]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [f.isNorm]
      · have hnc : ¬ Nat.Coprime (p ^ t) (p ^ m) := fun hc ↦ by
          have h1 : p ∣ Nat.gcd (p ^ t) (p ^ m) :=
            Nat.dvd_gcd (dvd_pow_self p ht0) (dvd_pow_self p (by omega))
          rw [hc.gcd_eq_one] at h1; exact hp.not_dvd_one h1
        rw [ite_eq_right_iff.mpr (fun h ↦ (ht0 h).elim),
          MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    rw [hLHS_eq] at hL1
    rw [← hL1]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    have _ : NeZero (p ^ (b : ℕ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [CuspForm.qExpansion_levelRaise_coeff (TauCeti.one_mem_strictPeriods_Gamma1_map N')]
    have hdvd_iff : p ^ (b : ℕ) ∣ p ^ t ↔ (b : ℕ) ≤ t := Nat.pow_dvd_pow_iff_le_right hp.one_lt
    by_cases hbt : (b : ℕ) ≤ t
    · simp only [hdvd_iff.mpr hbt, hbt, ↓reduceIte, Nat.pow_div hbt hp.pos]
    · simp only [show ¬ p ^ (b : ℕ) ∣ p ^ t from fun h ↦ hbt (hdvd_iff.mp h), hbt, ↓reduceIte]
  let cg : ℂ := g.dirichletLift p * (p : ℂ) ^ (k - 1)
  let β : Fin (r + 1) → ℂ := fun b ↦
    if (b : ℕ) = 0 then 1
    else if (b : ℕ) = 1 then -(qExpansion 1 g.toCuspForm).coeff p
    else if (b : ℕ) = 2 then cg
    else 0
  have hβ_sum : ∀ t : ℕ, t ≤ r →
      ∑ b : Fin (r + 1), β b * (if (b : ℕ) ≤ t then
        (qExpansion 1 g.toCuspForm).coeff (p ^ (t - (b : ℕ))) else 0) =
      if t = 0 then 1 else 0 := fun t ht ↦ by
    have hrec : ∀ u : ℕ, (qExpansion 1 g.toCuspForm).coeff (p ^ (u + 2)) =
        (qExpansion 1 g.toCuspForm).coeff p * (qExpansion 1 g.toCuspForm).coeff (p ^ (u + 1)) -
          cg * (qExpansion 1 g.toCuspForm).coeff (p ^ u) := fun u ↦ by
      have h := g.toEigenform.qExpansion_coeff_prime_pow_add_two
        g.toEigenform_qExpansion_coeff_one hp u
      simpa [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, Newform.dirichletLift_def, cg]
        using h
    rcases t with _ | _ | u
    · rw [Finset.sum_eq_single (⟨0, Nat.succ_pos r⟩ : Fin (r + 1))]
      · simp [β, g.isNorm]
      · intro b _ hb
        have hb0 : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
        simp [show ¬ (b : ℕ) ≤ 0 by omega]
      · simp
    · have h1r : 1 < r + 1 := by omega
      rw [Finset.sum_eq_add (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ⟨1, h1r⟩ (by simp [Fin.ext_iff])]
      · simp [β, g.isNorm]
      · intro b _ ⟨hb0, hb1⟩
        have hgt : 2 ≤ (b : ℕ) := by
          have h0 : (b : ℕ) ≠ 0 := fun h ↦ hb0 (Fin.ext h)
          have h1 : (b : ℕ) ≠ 1 := fun h ↦ hb1 (Fin.ext h)
          omega
        simp [show ¬ (b : ℕ) ≤ 1 by omega]
      · simp
      · simp
    · have h1r : 1 < r + 1 := by omega
      have h2r : 2 < r + 1 := by omega
      have hsub : ∀ b : Fin (r + 1), b ∉ ({⟨0, Nat.succ_pos r⟩, ⟨1, h1r⟩, ⟨2, h2r⟩} : Finset _) →
          β b * (if (b : ℕ) ≤ u + 2 then
            (qExpansion 1 g.toCuspForm).coeff (p ^ (u + 2 - (b : ℕ))) else 0) = 0 := fun b hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        have h0 : (b : ℕ) ≠ 0 := fun h ↦ hb.1 (Fin.ext h)
        have h1 : (b : ℕ) ≠ 1 := fun h ↦ hb.2.1 (Fin.ext h)
        have h2 : (b : ℕ) ≠ 2 := fun h ↦ hb.2.2 (Fin.ext h)
        have hβ0 : β b = 0 := by dsimp only [β]; simp [h0, h1, h2]
        rw [hβ0, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun b _ hb ↦ hsub b hb),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_singleton]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero,
        show (1 : ℕ) ≤ u + 2 by omega, show (2 : ℕ) ≤ u + 2 by omega,
        show u + 2 - 1 = u + 1 by omega, Nat.add_sub_cancel, β, one_ne_zero,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, one_mul,
        show u + 2 ≠ 0 by omega, hrec u]
      ring
  have hα_eq_β : ∀ b : Fin (r + 1), α b = β b := by
    suffices ∀ t : ℕ, (ht : t < r + 1) → α ⟨t, ht⟩ = β ⟨t, ht⟩ from fun b ↦ this b.1 b.2
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      have hdiff : ∑ b : Fin (r + 1), (α b - β b) * (if (b : ℕ) ≤ t then
          (qExpansion 1 g.toCuspForm).coeff (p ^ (t - (b : ℕ))) else 0) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [hcoeff_F t (Nat.lt_succ_iff.mp ht), hβ_sum t (Nat.lt_succ_iff.mp ht), sub_self]
      rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin (r + 1))] at hdiff
      · simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, g.isNorm, mul_one] at hdiff
        exact sub_eq_zero.mp hdiff
      · intro b _ hbt
        by_cases hle : (b : ℕ) ≤ t
        · have hlt : (b : ℕ) < t := lt_of_le_of_ne hle (fun h ↦ hbt (Fin.ext h))
          rw [ih b.1 hlt b.2, sub_self, zero_mul]
        · simp [hle]
      · simp
  -- Show `s = 2 * m` by contradiction using `normalizedFricke_cuspForm_twist_eq`.
  have hs_eq : s = 2 * m := by
    by_contra hs_ne
    have hs_lt : s < 2 * m := lt_of_le_of_ne hs_le hs_ne
    have hcond_le : g.dirichletLift.conductor.factorization p ≤ m := by
      let L₁ := N₀ * p ^ m
      have hL1_pos : 0 < L₁ := Nat.mul_pos hN0_pos (pow_pos hp.pos m)
      have hNL1 : N ∣ L₁ := by
        rw [ordCompl_mul_ordProj_eq p N]
        exact mul_dvd_mul_left N₀ (pow_dvd_pow p (by omega))
      have hML1 : p ^ m ∣ L₁ := dvd_mul_left _ _
      have hL1L : L₁ ∣ L := by
        dsimp only [L₁, L, N₀]; rw [sq, ← mul_assoc]; exact dvd_mul_right _ _
      let ξ₁ : DirichletCharacter ℂ L₁ :=
        f.dirichletLift.changeLevel hNL1 * (ψ.changeLevel hML1) ^ 2
      have hcl_eq : g.dirichletLift.changeLevel hN'L = ξ₁.changeLevel hL1L := by
        refine MulChar.ext fun u ↦ ?_
        have h1 := congrArg (fun φ : (ZMod L)ˣ →* ℂˣ ↦ ((φ u : ℂˣ) : ℂ))
          (f.primitiveTwist_χ_comp_unitsMap ψ hN'L (dvd_of_mul_right_dvd hNL)
            (dvd_of_mul_left_dvd hML))
        have hL_val : (g.dirichletLift.changeLevel hN'L) (u : ZMod L) =
            ((g.χ (ZMod.unitsMap hN'L u) : ℂˣ) : ℂ) := by
          rw [← MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_toUnitHom,
            MonoidHom.comp_apply, Newform.dirichletLift_toUnitHom]
        have hR_val : (ξ₁.changeLevel hL1L) (u : ZMod L) =
            ((f.χ (ZMod.unitsMap (dvd_of_mul_right_dvd hNL) u) : ℂˣ) : ℂ) *
              (ψ (ZMod.unitsMap (dvd_of_mul_left_dvd hML) u : ZMod (p ^ m))) ^ 2 := by
          have hu_eq : ∀ {a b c : ℕ} [NeZero c] (hab : a ∣ b) (hbc : b ∣ c) (v : (ZMod c)ˣ),
              ZMod.unitsMap hab (ZMod.unitsMap hbc v) = ZMod.unitsMap (hab.trans hbc) v := by
            intro a b c _ hab hbc v
            apply Units.ext
            change ZMod.castHom hab (ZMod a) (ZMod.castHom hbc (ZMod b) (v : ZMod c)) =
              ZMod.castHom (hab.trans hbc) (ZMod a) (v : ZMod c)
            rw [← ZMod.natCast_zmod_val (v : ZMod c), map_natCast, map_natCast, map_natCast]
          rw [← MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_toUnitHom,
            MonoidHom.comp_apply, MulChar.coe_toUnitHom]
          dsimp only [ξ₁]
          rw [MulChar.mul_apply, sq, MulChar.mul_apply, ← sq,
            ← MulChar.coe_toUnitHom (f.dirichletLift.changeLevel hNL1),
            DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_apply,
            Newform.dirichletLift_toUnitHom,
            ← MulChar.coe_toUnitHom (ψ.changeLevel hML1),
            DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_apply,
            MulChar.coe_toUnitHom, hu_eq, hu_eq]
        rw [hL_val, hR_val]
        simpa [g, MulChar.coe_toUnitHom] using h1
      have hcdvd : g.dirichletLift.conductor ∣ L₁ := by
        rw [← g.dirichletLift.conductor_changeLevel hN'L, hcl_eq,
          ξ₁.conductor_changeLevel hL1L]
        exact ξ₁.conductor_dvd_level
      have hfac := (Nat.factorization_le_iff_dvd g.dirichletLift.conductor_ne_zero
        hL1_pos.ne').mpr hcdvd p
      rw [Nat.factorization_mul hN0_pos.ne' (pow_ne_zero m hp.ne_zero), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_ordCompl hp (NeZero.ne N)), zero_add,
        hp.factorization_pow, Finsupp.single_eq_same] at hfac
      exact hfac
    have hactive : ∀ b : Fin (r + 1), α b ≠ 0 → (b : ℕ) < r := fun b hb ↦ by
      rw [hα_eq_β b] at hb
      rcases eq_or_ne s 0 with hs0 | hs0
      · have hb2 : (b : ℕ) ≤ 2 := by
          by_contra hgt
          exact hb (by dsimp only [β]; simp [show (b : ℕ) ≠ 0 by omega,
            show (b : ℕ) ≠ 1 by omega, show (b : ℕ) ≠ 2 by omega])
        omega
      · have hpN' : p ∣ N' := by
          rw [hN'_q]; exact dvd_mul_of_dvd_right (dvd_pow_self p hs0) N₀
        have hcg0 : cg = 0 := by
          dsimp only [cg]
          rw [g.dirichletLift_apply_eq_zero p (fun hc ↦ hp.not_dvd_one
            (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpN')), zero_mul]
        by_cases hs1 : s ≤ 2 * m - 2
        · have hb1 : (b : ℕ) ≤ 1 := by
            by_contra hgt
            exact hb (by
              dsimp only [β]
              simp only [show (b : ℕ) ≠ 0 by omega, show (b : ℕ) ≠ 1 by omega, ↓reduceIte]
              split_ifs <;> simp [hcg0])
          omega
        · have hs_eq1 : s = 2 * m - 1 := by omega
          have hap0 : (qExpansion 1 g.toCuspForm).coeff p = 0 :=
            g.qExpansion_coeff_prime_eq_zero_of_factorization_conductor_lt hp
              (by rw [show (f.primitiveTwistLevel ψ).factorization p = s from hN'_fac]; omega)
              (by rw [show (f.primitiveTwistLevel ψ).factorization p = s from hN'_fac]; omega)
          have hb0 : (b : ℕ) = 0 := by
            by_contra hgt
            exact hb (by
              dsimp only [β]
              simp only [hgt, ↓reduceIte]
              split_ifs <;> simp [hap0, hcg0])
          omega
    have hWF_zero : ∀ n : ℕ, (qExpansion 1 (normalizedFrickeOperatorCusp k F)).coeff n = 0 := by
      intro n
      by_cases hpn : p ∣ n
      · rw [normalizedFricke_cuspForm_twist_eq hp hm f.toCuspForm f.mem_charSpace ψ hψ,
          FunLike.coe_smul,
          ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map L),
          _root_.map_smul, smul_eq_mul, CuspForm.qExpansion_twist_coeff]
        have hnc : ¬ Nat.Coprime n (p ^ m) := fun hc ↦ hp.not_dvd_one
          (hc.gcd_eq_one ▸ Nat.dvd_gcd hpn (dvd_pow_self p (by omega)))
        rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul, mul_zero]
      · have hWF_sum : normalizedFrickeOperatorCusp k F =
            ∑ b : Fin (r + 1), α b • normalizedFrickeOperatorCusp k (V b) := by
          rw [← hα, map_sum]; simp only [_root_.map_smul]
        have hq := congrArg (CuspForm.qExpansionCoeffₗ one_pos
          (TauCeti.one_mem_strictPeriods_Gamma1_map L) k n) hWF_sum
        rw [map_sum] at hq
        simp only [_root_.map_smul, CuspForm.qExpansionCoeffₗ_apply, smul_eq_mul] at hq
        rw [hq]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hα0 : α b = 0
        · rw [hα0, zero_mul]
        · have hlt : (b : ℕ) < r := hactive b hα0
          let d := r - (b : ℕ)
          have hd_pos : 1 ≤ d := by omega
          have _ : NeZero (p ^ (b : ℕ)) := ⟨pow_ne_zero _ hp.ne_zero⟩
          have _ : NeZero (p ^ d) := ⟨pow_ne_zero _ hp.ne_zero⟩
          have hL_prod : p ^ (b : ℕ) * N' * p ^ d = L := by
            dsimp only [L, N₀, d, r]; rw [hN'_q]
            calc p ^ (b : ℕ) * (ordCompl[p] N * p ^ s) * p ^ (2 * m - s - (b : ℕ))
                = ordCompl[p] N * (p ^ (b : ℕ) * p ^ s * p ^ (2 * m - s - (b : ℕ))) := by ring
              _ = ordCompl[p] N * p ^ (2 * m) := by
                  rw [← pow_add, ← pow_add]; congr 2; omega
              _ = ordCompl[p] N * (p ^ m) ^ 2 := by rw [← pow_mul, mul_comm m 2]
          have hDN' : p ^ d * N' ∣ L := ⟨p ^ (b : ℕ), by rw [← hL_prod]; ring⟩
          obtain ⟨c, hc⟩ := normalizedFricke_levelRaise_eq_smul hL_prod (hpb b) hDN' g.toCuspForm
          change α b * (qExpansion 1 (normalizedFrickeOperatorCusp k (V b))).coeff n = 0
          dsimp only [V]
          rw [hc, FunLike.coe_smul,
            ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map L),
            _root_.map_smul, smul_eq_mul,
            CuspForm.qExpansion_levelRaise_coeff (TauCeti.one_mem_strictPeriods_Gamma1_map N')]
          have hnd : ¬ p ^ d ∣ n := fun hdvd ↦ hpn ((dvd_pow_self p (by omega)).trans hdvd)
          simp only [hnd, ↓reduceIte, mul_zero]
    have hWF0 : normalizedFrickeOperatorCusp k F = 0 :=
      CuspForm.qExpansion_injective one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map L)
        (PowerSeries.ext fun n ↦ by
          dsimp only; rw [hWF_zero n, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero])
    have hFF0 := congrArg (normalizedFrickeOperatorCusp k) hWF0
    rw [normalizedFrickeOperatorCusp_normalizedFrickeOperatorCusp_apply, map_zero] at hFF0
    have hF0 : F = 0 := (smul_eq_zero.mp hFF0).resolve_left (zpow_ne_zero k (by norm_num))
    have h1 := CuspForm.qExpansion_twist_coeff ψ hNL hML f.toCuspForm 1
    simp [F, hF0, f.isNorm, UpperHalfPlane.qExpansion_zero] at h1
  have hr0 : r = 0 := by omega
  have hα0 : α ⟨0, Nat.succ_pos r⟩ = 1 := by rw [hα_eq_β]; simp [β]
  have hF_eq_V0 : F = V ⟨0, Nat.succ_pos r⟩ := by
    rw [← hα, Finset.sum_eq_single (⟨0, Nat.succ_pos r⟩ : Fin (r + 1))]
    · rw [hα0, one_smul]
    · intro b _ hb; exact (hb (Fin.ext (by omega))).elim
    · simp
  ext τ
  exact (congrFun (congrArg DFunLike.coe hF_eq_V0) τ).trans (by simp [V]; rfl)

private lemma modularForm_L_cuspForm_twist_eq_primitiveTwist_local {p N m : ℕ} [NeZero N]
    (hp : p.Prime) (hm : max 2 (N.factorization p + 1) ≤ m) {k : ℤ} (hk0 : 0 < k)
    (f : Newform N k) [NeZero (p ^ m)] (ψ : DirichletCharacter ℂ (p ^ m)) (hψ : ψ.IsPrimitive)
    (s : ℂ) :
    let L := ordCompl[p] N * (p ^ m) ^ 2
    have _ : NeZero L :=
      ⟨(Nat.mul_pos (Nat.ordCompl_pos p (NeZero.ne N)) (pow_pos (pow_pos hp.pos m) 2)).ne'⟩
    ∀ (hNL : N * p ^ m ∣ L) (hML : p ^ m * p ^ m ∣ L),
      ModularForm.L hk0 (CuspForm.twist ψ hNL hML f.toCuspForm) s =
        ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm s := by
  intro L hLnz hNL hML
  have hcoe := coe_cuspForm_twist_eq_primitiveTwist_of_ramified hp hm f ψ hψ hNL hML
  have hfun := CuspForm.eq_strictWidthInfty_cpow_mul_L (f.primitiveTwist ψ).toCuspForm hk0
    (CuspForm.differentiable_L hk0 (CuspForm.twist ψ hNL hML f.toCuspForm))
    (fun {z} hz ↦ by
      have h1 := CuspForm.LSeries_qExpansion_coeff_eq hk0 (CuspForm.twist ψ hNL hML f.toCuspForm) hz
      simp only [CongruenceSubgroup.strictWidthInfty_Gamma1, Complex.ofReal_one,
        Complex.one_cpow, one_mul] at h1 ⊢
      rw [← h1, hcoe])
  have hpt := congrFun hfun s
  simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using hpt

/-- **Asymmetric Central Approximate Functional Equation for Primitive $p$-Power Newform Twists**
(Rohrlich 1984, *Invent. Math.* **75**, §2): for every prime $p$, level $N \ge 1$, even weight
$k = 2 j \ge 2$, newform $f \in \mathrm{Newform}(N, k)$, depth $m \ge \max(2, v_p(N) + 1)$,
primitive character $\psi \bmod p^m$, and arbitrary split parameter $Y > 0$,
$$L(f \otimes \psi, j) = \sum_{n=1}^\infty \frac{a_n(f)\,\psi(n)}{n^j}\,
    W_j\!\left(\frac{2\pi n Y}{\sqrt{L}}\right)
  + (-1)^j \omega_\psi \sum_{n=1}^\infty \frac{a_n(g_0)\,\psi'(n)}{n^j}\,
    W_j\!\left(\frac{2\pi n}{Y\sqrt{L}}\right),$$
where $L = \mathrm{ordCompl}[p](N) \cdot p^{2 m}$, $g_0 = \mathcal{W}_{N_0}(f)$, and
$\psi' = \psi^{-1}\tilde{\eta}^{-1}$. -/
theorem newform_primitiveTwist_central_afe {p N m k j : ℕ} [NeZero N] (hp : p.Prime)
    (hm : max 2 (N.factorization p + 1) ≤ m) (hk : 2 ≤ k) (hkj : k = 2 * j) (hk0 : 0 < (k : ℤ))
    (f : Newform N (k : ℤ)) [NeZero (p ^ m)] (ψ : DirichletCharacter ℂ (p ^ m))
    (hψ : ψ.IsPrimitive) {Y : ℝ} (hY : 0 < Y) :
    let N₀ := ordCompl[p] N
    let L := N₀ * (p ^ m) ^ 2
    let hem : N.factorization p ≤ m := by omega
    let ηLift := DirichletCharacter.changeLevel (pow_dvd_pow p hem) (nebentypusPrimePart hp f.χ)
    let ψ' := ψ⁻¹ * ηLift⁻¹
    ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm (j : ℂ) =
      (∑' n : ℕ, (qExpansion 1 f.toCuspForm).coeff n * ψ n / ((n : ℂ) ^ j) *
          (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ)) +
      (-1 : ℂ) ^ j * twistedFrickeScalar hp hem f.χ ψ *
        (∑' n : ℕ, (qExpansion 1 (coprimeAtkinLehnerCompanion hp f.toCuspForm)).coeff n *
            ψ' n / ((n : ℂ) ^ j) *
          (centralExpWeight j (2 * Real.pi * (n : ℝ) / (Y * Real.sqrt L)) : ℂ)) := by
  intro N₀ L hem ηLift ψ'
  have hj : 1 ≤ j := by omega
  have hL_pos : 0 < L := Nat.mul_pos (Nat.ordCompl_pos p (NeZero.ne N))
    (pow_pos (pow_pos hp.pos m) 2)
  have _ : NeZero L := ⟨hL_pos.ne'⟩
  have hNL : N * p ^ m ∣ L := by
    have hfac : N = N₀ * p ^ N.factorization p := ordCompl_mul_ordProj_eq p N
    rw [hfac, mul_assoc]
    dsimp only [L]
    rw [sq, ← pow_add, ← pow_add]
    exact mul_dvd_mul_left N₀ (pow_dvd_pow p (by omega))
  have hML : p ^ m * p ^ m ∣ L := by
    dsimp only [L]; rw [sq]; exact dvd_mul_left _ _
  have hL_eq := modularForm_L_cuspForm_twist_eq_primitiveTwist_local hp hm hk0 f ψ hψ (j : ℂ)
    hNL hML
  rw [← hL_eq, cuspForm_central_afe hkj hj hk0 (CuspForm.twist ψ hNL hML f.toCuspForm) hY,
    normalizedFricke_cuspForm_twist_eq hp hm f.toCuspForm f.mem_charSpace ψ hψ]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    rw [CuspForm.qExpansion_twist_coeff, mul_comm (ψ n)]
  · rw [mul_assoc, ← tsum_mul_left (a := twistedFrickeScalar hp hem f.χ ψ)]
    refine congrArg (fun x : ℂ ↦ (-1 : ℂ) ^ j * x) (tsum_congr fun n ↦ ?_)
    rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map L),
      _root_.map_smul, smul_eq_mul, CuspForm.qExpansion_twist_coeff]
    ring

end CentralWeightAndAFE

end PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly

