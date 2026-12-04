/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly.RankinCoeffBound
public import PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly.TwistedFrickeAfe
public import PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly.TwistedKloostermanSum
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.RohrlichCyclotomic
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rohrlich's Central-Point Cyclotomic Twist Nonvanishing Theorem

Under strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module
proves Rohrlich's unconditional central-point cyclotomic twist nonvanishing theorem for arbitrary
normalized cuspidal newforms of even weight $k \ge 2$, arbitrary level $N \ge 1$, and arbitrary
prime $p$ including $p \mid N$ and $p = 2$ (Rohrlich 1984, *Invent. Math.* **75**, 409--423,
Theorem 1):

1. **Primitive Cyclotomic Central-Point Average Convergence**:
   defining
   $$\mathrm{Avg}_{p^m}^{\mathrm{prim}}(f, k/2)
     := \frac{1}{\varphi^*(p^m)} \sum_{\substack{\psi \bmod p^m \\ \psi\text{ primitive}}}
       L(f \otimes \psi, k/2),$$
   proves unconditionally that $\mathrm{Avg}_{p^m}^{\mathrm{prim}}(f, k/2) \to 1$ as
   $m \to \infty$ (`rohrlichCentralPrimitiveAverage_tendsto_one`). The proof combines:
   - the asymmetric central approximate functional equation (`TwistedFrickeAfe`) at the cutoff
     $Y_m = p^{-m / 16}$;
   - the Rankin--Selberg Fourier coefficient bound $\|a_n(f)\| \le C\,n^{k/2 - 1/8}$
     (`RankinCoeffBound`), giving $O(p^{-m/16})$ decay on the first-sum tail
     $n \equiv 1 \pmod{p^{m-1}}$;
   - the all-prime twisted prime-power Kloosterman/Gauss-sum average bound
     $\le 8 \sqrt{p} / \sqrt{p^m}$ (`TwistedKloostermanSum`) paired with dyadic Cauchy--Schwarz
     mean-square control of $g_0 = \mathcal{W}_{N_0}(f)$, giving $O(p^{-m/32})$ decay on the dual
     sum.
2. **Unconditional Central-Point and All-Critical-Integer Nonvanishing Corollaries**:
   derives `exists_primitiveTwist_centralL_ne_zero_eventually` (with quantitative lower bound
   $\|L(f \otimes \psi, k/2)\| \ge 1/2$ for all sufficiently large $m$),
   `exists_primitiveTwist_centralL_ne_zero_of_two_mul_eq` (direct $2 j = k$ plug-in),
   `exists_primitiveTwist_centralL_ne_zero_above_depth`, and
   `exists_primitiveTwist_allCriticalL_ne_zero_eventually` (simultaneous nonvanishing at EVERY
   critical integer $1 \le j \le k - 1$ for every sufficiently large $m$).
3. **Ground Witness & Sharpness**:
   provides the closed $0$-binder ground witness on Ramanujan's discriminant newform
   `rohrlichDiscriminantNewform` at the central point $s = 6$ for $p \in \{2, 3, 5, 7\}$, together
   with the root-number sharpness theorem showing that individual central values vanish whenever
   the functional equation sign is $-1$.

## Main declarations

* `rohrlichCentralPrimitiveAverage`
* `rohrlichCentralPrimitiveAverage_tendsto_one`
* `exists_primitiveTwist_centralL_ne_zero_eventually`
* `exists_primitiveTwist_centralL_ne_zero_of_two_mul_eq`
* `exists_primitiveTwist_centralL_ne_zero_above_depth`
* `exists_primitiveTwist_allCriticalL_ne_zero_eventually`
* `rohrlichCentralTwist_discriminant_ne_zero`
* `rohrlichCentralTwist_sharpness_oddSign_vanishes`
-/

public section
noncomputable section

open Complex CongruenceSubgroup DirichletCharacter Filter HeckeRing.GL2 Matrix.SpecialLinearGroup
open ModularForm PaperLib.NumberTheory.Iwasawa.KatoSelmer TauCeti Topology UpperHalfPlane ZMod
open scoped BigOperators MatrixGroups ModularForm Real

namespace PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly

/-! ### 1. Elementary Tail and Dyadic Mean-Square Estimates -/

section AnalyticTailHelpers

private lemma exp_neg_div_one_sub_le_inv {α : ℝ} (hα : 0 < α) :
    Real.exp (-α) / (1 - Real.exp (-α)) ≤ α⁻¹ := by
  have h1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hden : 0 < 1 - Real.exp (-α) := sub_pos.mpr h1
  rw [div_le_iff₀ hden]
  have hstep : (1 + α) * Real.exp (-α) ≤ 1 := by
    have hle : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
    calc (1 + α) * Real.exp (-α) ≤ Real.exp α * Real.exp (-α) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : α * Real.exp (-α) ≤ 1 - Real.exp (-α) := by linarith
  calc Real.exp (-α) = α⁻¹ * (α * Real.exp (-α)) := (inv_mul_cancel_left₀ hα.ne' _).symm
    _ ≤ α⁻¹ * (1 - Real.exp (-α)) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα.le)

private lemma tsum_exp_neg_succ_le_inv {α : ℝ} (hα : 0 < α) :
    (∑' t : ℕ, Real.exp (-(α * ((t + 1 : ℕ) : ℝ)))) ≤ α⁻¹ := by
  have hr_nn : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hcongr : (fun t : ℕ ↦ Real.exp (-(α * ((t + 1 : ℕ) : ℝ)))) =
      fun t : ℕ ↦ Real.exp (-α) * (Real.exp (-α)) ^ t := by
    funext t
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, ← div_eq_mul_inv]
  exact exp_neg_div_one_sub_le_inv hα

private lemma dyadic_sqrt_exp_sum_le {X : ℝ} (hX : 1 ≤ X) (R : ℕ) :
    ∑ r ∈ Finset.range R, Real.sqrt ((2 ^ r : ℕ) : ℝ) *
        Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X))) ≤
      8 * Real.sqrt (2 * X) := by
  have h2X_pos : 0 < 2 * X := by linarith
  let K : ℕ := Nat.log 2 ⌊2 * X⌋₊
  have hfloor_ge2 : 2 ≤ ⌊2 * X⌋₊ := (Nat.le_floor_iff h2X_pos.le).mpr (by norm_num; linarith)
  have hfloor_ne : ⌊2 * X⌋₊ ≠ 0 := by omega
  have h2K_le : ((2 ^ K : ℕ) : ℝ) ≤ 2 * X := by
    have h1 : 2 ^ K ≤ ⌊2 * X⌋₊ := Nat.pow_log_le_self 2 hfloor_ne
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le h2X_pos.le)
  have h2X_lt : 2 * X < ((2 ^ (K + 1) : ℕ) : ℝ) := by
    have h1 : ⌊2 * X⌋₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊2 * X⌋₊
    exact (Nat.lt_floor_add_one (2 * X)).trans_le (by exact_mod_cast h1)
  have hsplit : ∑ r ∈ Finset.range R,
      Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X))) =
      (∑ r ∈ (Finset.range R).filter (· ≤ K),
        Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) +
      (∑ r ∈ (Finset.range R).filter (fun r ↦ ¬ r ≤ K),
        Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hlow : (∑ r ∈ (Finset.range R).filter (· ≤ K),
      Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) ≤
      4 * Real.sqrt (2 * X) := by
    have hsub : (Finset.range R).filter (· ≤ K) ⊆ Finset.range (K + 1) := fun r hr ↦ by
      rw [Finset.mem_filter] at hr
      exact Finset.mem_range.mpr (by omega)
    have hsqrt_pow : ∀ n : ℕ, Real.sqrt ((2 ^ n : ℕ) : ℝ) = (Real.sqrt 2) ^ n := fun n ↦ by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    have h1 : (∑ r ∈ (Finset.range R).filter (· ≤ K),
        Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) ≤
        ∑ r ∈ Finset.range (K + 1), (Real.sqrt 2) ^ r := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ by positivity).trans
        (Finset.sum_le_sum fun r _ ↦ ?_)
      have hexp1 : Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      rw [hsqrt_pow r]
      exact (mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans_eq (mul_one _)
    have hsq2_gt : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]; norm_num
    have hsq2_sub_pos : 0 < Real.sqrt 2 - 1 := sub_pos.mpr hsq2_gt
    have hgeom : ∑ r ∈ Finset.range (K + 1), (Real.sqrt 2) ^ r =
        ((Real.sqrt 2) ^ (K + 1) - 1) / (Real.sqrt 2 - 1) :=
      geom_sum_eq hsq2_gt.ne' (K + 1)
    have hratio : Real.sqrt 2 / (Real.sqrt 2 - 1) ≤ 4 := by
      rw [div_le_iff₀ hsq2_sub_pos]
      have hsq2_ge : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    have hpow_le : (Real.sqrt 2) ^ K ≤ Real.sqrt (2 * X) := by
      rw [← hsqrt_pow K]
      exact Real.sqrt_le_sqrt h2K_le
    calc (∑ r ∈ (Finset.range R).filter (· ≤ K),
          Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X))))
        ≤ ((Real.sqrt 2) ^ (K + 1) - 1) / (Real.sqrt 2 - 1) := h1.trans_eq hgeom
      _ ≤ (Real.sqrt 2) ^ (K + 1) / (Real.sqrt 2 - 1) := by
          gcongr; linarith
      _ = (Real.sqrt 2 / (Real.sqrt 2 - 1)) * (Real.sqrt 2) ^ K := by
          rw [pow_succ']; ring
      _ ≤ 4 * Real.sqrt (2 * X) :=
          mul_le_mul hratio hpow_le (by positivity) (by norm_num)
  have hhigh : (∑ r ∈ (Finset.range R).filter (fun r ↦ ¬ r ≤ K),
      Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) ≤
      4 * Real.sqrt (2 * X) := by
    let term : ℕ → ℝ := fun t ↦
      Real.sqrt ((2 ^ (K + 1 + t) : ℕ) : ℝ) *
        Real.exp (-(((2 ^ (K + 1 + t) : ℕ) : ℝ) / (2 * X)))
    have hterm_le : ∀ t : ℕ,
        term t ≤ (2 * Real.sqrt (2 * X)) * Real.exp (-((1 / 2 : ℝ) * ((t + 1 : ℕ) : ℝ))) :=
      fun t ↦ by
        let u : ℝ := ((2 ^ (K + 1 + t) : ℕ) : ℝ) / (2 * X)
        have hu_ge : ((t + 1 : ℕ) : ℝ) ≤ u := by
          dsimp only [u]
          rw [le_div_iff₀ h2X_pos, pow_add, Nat.cast_mul]
          have h2t : ((t + 1 : ℕ) : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by
            exact_mod_cast Nat.lt_two_pow_self (n := t)
          calc ((t + 1 : ℕ) : ℝ) * (2 * X)
              ≤ ((2 ^ t : ℕ) : ℝ) * ((2 ^ (K + 1) : ℕ) : ℝ) :=
                mul_le_mul h2t h2X_lt.le h2X_pos.le (by positivity)
            _ = ((2 ^ (K + 1) : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) := mul_comm _ _
        have hu1 : 1 ≤ u := le_trans (by exact_mod_cast Nat.succ_pos t) hu_ge
        have hsqrt_u : Real.sqrt u ≤ u := by
          have : Real.sqrt u ≤ Real.sqrt (u ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_sq (by linarith)] at this
        have hu_exp : u * Real.exp (-u) ≤ 2 * Real.exp (-u / 2) := by
          have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
          calc u * Real.exp (-u) = 2 * (u / 2) * Real.exp (-u) := by ring
            _ ≤ 2 * Real.exp (u / 2) * Real.exp (-u) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
                  (Real.exp_pos _).le
            _ = 2 * (Real.exp (u / 2) * Real.exp (-u)) := by ring
            _ = 2 * Real.exp (-u / 2) := by rw [← Real.exp_add]; congr 2; ring
        have hsq_eq : Real.sqrt ((2 ^ (K + 1 + t) : ℕ) : ℝ) =
            Real.sqrt (2 * X) * Real.sqrt u := by
          dsimp only [u]
          rw [Real.sqrt_div (by positivity), mul_div_cancel₀ _ (Real.sqrt_pos.mpr h2X_pos).ne']
        dsimp only [term]
        rw [hsq_eq, show ((2 ^ (K + 1 + t) : ℕ) : ℝ) / (2 * X) = u from rfl, mul_assoc]
        calc Real.sqrt (2 * X) * (Real.sqrt u * Real.exp (-u))
            ≤ Real.sqrt (2 * X) * (u * Real.exp (-u)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsqrt_u (Real.exp_pos _).le) (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt (2 * X) * (2 * Real.exp (-u / 2)) :=
              mul_le_mul_of_nonneg_left hu_exp (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt (2 * X) * (2 * Real.exp (-((1 / 2 : ℝ) * ((t + 1 : ℕ) : ℝ)))) := by
              gcongr; linarith
          _ = (2 * Real.sqrt (2 * X)) * Real.exp (-((1 / 2 : ℝ) * ((t + 1 : ℕ) : ℝ))) := by ring
    have hsub_sum : (∑ r ∈ (Finset.range R).filter (fun r ↦ ¬ r ≤ K),
        Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) ≤
        ∑ t ∈ Finset.range R, term t := by
      have hinj : Set.InjOn (fun r : ℕ ↦ r - (K + 1))
          ((Finset.range R).filter (fun r ↦ ¬ r ≤ K)) := by
        intro r₁ hr₁ r₂ hr₂ heq
        dsimp only at heq
        have h1 : K + 1 ≤ r₁ := by have := (Finset.mem_filter.mp hr₁).2; omega
        have h2 : K + 1 ≤ r₂ := by have := (Finset.mem_filter.mp hr₂).2; omega
        omega
      have hmaps : Set.MapsTo (fun r : ℕ ↦ r - (K + 1))
          ((Finset.range R).filter (fun r ↦ ¬ r ≤ K)) (Finset.range R) := by
        intro r hr
        have hR : r < R := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        dsimp only
        exact Finset.mem_range.mpr (by omega)
      have hsum_eq :
          ∑ r ∈ (Finset.range R).filter (fun r ↦ ¬ r ≤ K),
            Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X))) =
          ∑ r ∈ (Finset.range R).filter (fun r ↦ ¬ r ≤ K), term (r - (K + 1)) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hge : K + 1 ≤ r := by have := (Finset.mem_filter.mp hr).2; omega
        dsimp only [term]
        rw [Nat.add_sub_of_le hge]
      rw [hsum_eq, ← Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h ↦ hinj hr₁ hr₂ h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun r hr ↦ hmaps hr)
        (fun t _ _ ↦ by dsimp only [term]; positivity)
    have hgeo_sum : Summable fun t : ℕ ↦
        (2 * Real.sqrt (2 * X)) * Real.exp (-((1 / 2 : ℝ) * ((t + 1 : ℕ) : ℝ))) := by
      have hcongr : ∀ t : ℕ, Real.exp (-((1 / 2 : ℝ) * ((t + 1 : ℕ) : ℝ))) =
          Real.exp (-(1 / 2 : ℝ)) * (Real.exp (-(1 / 2 : ℝ))) ^ t := fun t ↦ by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      simp_rw [hcongr]
      exact ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _).mul_left _
    calc (∑ r ∈ (Finset.range R).filter (fun r ↦ ¬ r ≤ K),
          Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X))))
        ≤ ∑ t ∈ Finset.range R, term t := hsub_sum
      _ ≤ ∑ t ∈ Finset.range R,
            (2 * Real.sqrt (2 * X)) * Real.exp (-((1 / 2 : ℝ) * ((t + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun t _ ↦ hterm_le t
      _ ≤ ∑' t : ℕ, (2 * Real.sqrt (2 * X)) * Real.exp (-((1 / 2 : ℝ) * ((t + 1 : ℕ) : ℝ))) :=
          hgeo_sum.sum_le_tsum (Finset.range R) (fun t _ ↦ by positivity)
      _ = (2 * Real.sqrt (2 * X)) * ∑' t : ℕ, Real.exp (-((1 / 2 : ℝ) * ((t + 1 : ℕ) : ℝ))) :=
          tsum_mul_left
      _ ≤ (2 * Real.sqrt (2 * X)) * ((1 / 2 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (tsum_exp_neg_succ_le_inv (by norm_num)) (by positivity)
      _ = 4 * Real.sqrt (2 * X) := by norm_num; ring
  linarith

private lemma cuspForm_meanSquare_bound {N k : ℕ} [NeZero N]
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ,
      ∑ n ∈ Finset.range M, ‖(qExpansion 1 g).coeff n‖ ^ 2 ≤ D * (M : ℝ) ^ k := by
  have hO := CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO g
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hO
  obtain ⟨D₀, hD₀⟩ := hO.bound
  rw [Filter.eventually_atTop] at hD₀
  obtain ⟨N₀, hN₀⟩ := hD₀
  let D_small : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, by simp⟩ fun M ↦
    ∑ n ∈ Finset.range M, ‖(qExpansion 1 g).coeff n‖ ^ 2
  refine ⟨max (max D₀ D_small) 0 + 1, by positivity, fun M ↦ ?_⟩
  have hD_ge0 : D₀ ≤ max (max D₀ D_small) 0 + 1 := by
    linarith [le_max_left D₀ D_small, le_max_left (max D₀ D_small) 0]
  have hD_geS : D_small ≤ max (max D₀ D_small) 0 + 1 := by
    linarith [le_max_right D₀ D_small, le_max_left (max D₀ D_small) 0]
  have hD_pos : 0 < max (max D₀ D_small) 0 + 1 := by positivity
  rcases eq_or_ne M 0 with rfl | hM0
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    positivity
  · by_cases hbig : N₀ ≤ M
    · have h1 := hN₀ M hbig
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.norm_of_nonneg (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hD_ge0 (by positivity))
    · have hlt : M < N₀ + 1 := by omega
      have hle : ∑ n ∈ Finset.range M, ‖(qExpansion 1 g).coeff n‖ ^ 2 ≤ D_small :=
        Finset.le_sup' (f := fun m ↦ ∑ n ∈ Finset.range m, ‖(qExpansion 1 g).coeff n‖ ^ 2)
          (Finset.mem_range.mpr hlt)
      have hpow : (1 : ℝ) ≤ (M : ℝ) ^ k := one_le_pow₀ (mod_cast Nat.pos_of_ne_zero hM0)
      calc ∑ n ∈ Finset.range M, ‖(qExpansion 1 g).coeff n‖ ^ 2
          ≤ D_small * 1 := by linarith
        _ ≤ (max (max D₀ D_small) 0 + 1) * (M : ℝ) ^ k :=
            mul_le_mul hD_geS hpow zero_le_one hD_pos.le

private lemma cuspForm_dyadic_weighted_sum_bound {N k j : ℕ} [NeZero N] (hkj : k = 2 * j)
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X →
      Summable (fun n : ℕ ↦ ‖(qExpansion 1 g).coeff n‖ / ((n : ℝ) ^ j) *
        centralExpWeight j ((n : ℝ) / X)) ∧
      (∑' n : ℕ, ‖(qExpansion 1 g).coeff n‖ / ((n : ℝ) ^ j) *
        centralExpWeight j ((n : ℝ) / X)) ≤ C * Real.sqrt (2 * X) := by
  obtain ⟨D, hD_pos, hD⟩ := cuspForm_meanSquare_bound g
  have ha0 : (qExpansion 1 g).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero g one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  let C : ℝ := Real.sqrt D * (4 : ℝ) ^ j * 8
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {X} hX ↦ ?_⟩
  have _hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let fR : ℕ → ℝ := fun n ↦
    ‖(qExpansion 1 g).coeff n‖ / ((n : ℝ) ^ j) * centralExpWeight j ((n : ℝ) / X)
  have hfR_nn : ∀ n : ℕ, 0 ≤ fR n := fun n ↦
    mul_nonneg (div_nonneg (norm_nonneg _) (by positivity))
      (centralExpWeight_nonneg j (by positivity))
  have hfR0 : fR 0 = 0 := by simp [fR, ha0]
  have hblock : ∀ r : ℕ,
      ∑ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), fR n ≤
        (Real.sqrt D * (4 : ℝ) ^ j) *
          (Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) := fun r ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (2 ^ r) (2 ^ (r + 1)))
      (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖(qExpansion 1 g).coeff n‖)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hcs
    have hcard : 2 ^ (r + 1) - 2 ^ r = 2 ^ r := by rw [pow_succ]; omega
    rw [hcard] at hcs
    have hsub_sq : ∑ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), ‖(qExpansion 1 g).coeff n‖ ^ 2 ≤
        D * ((2 ^ (r + 1) : ℕ) : ℝ) ^ k :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2) (fun _ _ _ ↦ sq_nonneg _)).trans
        (hD (2 ^ (r + 1)))
    have hsq_sum : (∑ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), ‖(qExpansion 1 g).coeff n‖) ^ 2 ≤
        (Real.sqrt D * (2 : ℝ) ^ j * ((2 ^ r : ℕ) : ℝ) ^ j * Real.sqrt ((2 ^ r : ℕ) : ℝ)) ^ 2 := by
      calc (∑ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), ‖(qExpansion 1 g).coeff n‖) ^ 2
          ≤ ((2 ^ r : ℕ) : ℝ) * (D * ((2 ^ (r + 1) : ℕ) : ℝ) ^ k) :=
            hcs.trans (mul_le_mul_of_nonneg_left hsub_sq (by positivity))
        _ = D * ((2 : ℝ) ^ (2 * j)) * (((2 ^ r : ℕ) : ℝ) ^ (2 * j)) * ((2 ^ r : ℕ) : ℝ) := by
            rw [hkj, pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_pow]; ring
        _ = (Real.sqrt D * (2 : ℝ) ^ j * ((2 ^ r : ℕ) : ℝ) ^ j *
              Real.sqrt ((2 ^ r : ℕ) : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hD_pos.le, Real.sq_sqrt (by positivity),
              ← pow_mul, ← pow_mul, mul_comm j 2]
    have hsum_an : ∑ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), ‖(qExpansion 1 g).coeff n‖ ≤
        Real.sqrt D * (2 : ℝ) ^ j * ((2 ^ r : ℕ) : ℝ) ^ j * Real.sqrt ((2 ^ r : ℕ) : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hsq_sum
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.sqrt_sq (by positivity)] at h1
    have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) ^ j := by positivity
    calc ∑ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), fR n
        ≤ ∑ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)),
            ‖(qExpansion 1 g).coeff n‖ / (((2 ^ r : ℕ) : ℝ) ^ j) *
              ((2 : ℝ) ^ j * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hge : ((2 ^ r : ℕ) : ℝ) ≤ (n : ℝ) := mod_cast (Finset.mem_Ico.mp hn).1
          have hW : centralExpWeight j ((n : ℝ) / X) ≤
              (2 : ℝ) ^ j * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X))) :=
            (centralExpWeight_le_two_pow_mul_exp j (by positivity)).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                rw [neg_div, neg_le_neg_iff, div_div, mul_comm X 2,
                  div_le_div_iff_of_pos_right (by positivity)]
                exact hge)) (by positivity))
          have hdiv : ‖(qExpansion 1 g).coeff n‖ / ((n : ℝ) ^ j) ≤
              ‖(qExpansion 1 g).coeff n‖ / (((2 ^ r : ℕ) : ℝ) ^ j) :=
            div_le_div_of_nonneg_left (norm_nonneg _) h2r_pos
              (pow_le_pow_left₀ (by positivity) hge j)
          exact mul_le_mul hdiv hW (centralExpWeight_nonneg j (by positivity)) (by positivity)
      _ = (∑ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), ‖(qExpansion 1 g).coeff n‖) /
            (((2 ^ r : ℕ) : ℝ) ^ j) *
            ((2 : ℝ) ^ j * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ (Real.sqrt D * (2 : ℝ) ^ j * ((2 ^ r : ℕ) : ℝ) ^ j * Real.sqrt ((2 ^ r : ℕ) : ℝ)) /
            (((2 ^ r : ℕ) : ℝ) ^ j) *
            ((2 : ℝ) ^ j * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) := by
          gcongr
      _ = (Real.sqrt D * (4 : ℝ) ^ j) *
            (Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) := by
          rw [show (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j by
            rw [← mul_pow]; norm_num]
          field_simp [h2r_pos.ne']
  have hrange_eq : ∀ R : ℕ,
      ∑ n ∈ Finset.range (2 ^ R), fR n =
        ∑ r ∈ Finset.range R, ∑ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), fR n := fun R ↦ by
    induction R with
    | zero => simp [hfR0]
    | succ R ih =>
      rw [Finset.sum_range_succ, ← ih, Finset.sum_range_add_sum_Ico _
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ R))]
  have hfin_bound : ∀ s : Finset ℕ, ∑ n ∈ s, fR n ≤ C * Real.sqrt (2 * X) := fun s ↦ by
    let R : ℕ := s.sup id + 1
    have hsub : s ⊆ Finset.range (2 ^ R) := fun n hn ↦ by
      rw [Finset.mem_range]
      have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
      exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.lt_two_pow_self (n := R)).le)
    calc ∑ n ∈ s, fR n
        ≤ ∑ n ∈ Finset.range (2 ^ R), fR n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hfR_nn _
      _ = ∑ r ∈ Finset.range R, ∑ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), fR n := hrange_eq R
      _ ≤ ∑ r ∈ Finset.range R, (Real.sqrt D * (4 : ℝ) ^ j) *
            (Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X)))) :=
          Finset.sum_le_sum fun r _ ↦ hblock r
      _ = (Real.sqrt D * (4 : ℝ) ^ j) *
            ∑ r ∈ Finset.range R,
              Real.sqrt ((2 ^ r : ℕ) : ℝ) * Real.exp (-(((2 ^ r : ℕ) : ℝ) / (2 * X))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.sqrt D * (4 : ℝ) ^ j) * (8 * Real.sqrt (2 * X)) :=
          mul_le_mul_of_nonneg_left (dyadic_sqrt_exp_sum_le hX R) (by positivity)
      _ = C * Real.sqrt (2 * X) := by dsimp only [C]; ring
  have hsum : Summable fR := summable_of_sum_le hfR_nn hfin_bound
  exact ⟨hsum, Real.tsum_le_of_sum_range_le hfR_nn fun N ↦ hfin_bound (Finset.range N)⟩

end AnalyticTailHelpers

/-! ### 2. Primitive Cyclotomic Central-Point Average and Rohrlich's Theorem -/

section MainTheorem

/-- The normalized primitive cyclotomic central-point $L$-value average
$$\frac{1}{\varphi^*(p^m)} \sum_{\substack{\psi \bmod p^m \\ \psi\text{ primitive}}}
  L(f \otimes \psi, k/2)$$
for a normalized cuspidal newform $f$ of weight $k > 0$ at prime-power depth $p^m$. -/
@[expose] noncomputable def rohrlichCentralPrimitiveAverage (p m : ℕ) {N k : ℕ} [NeZero N]
    (hk0 : 0 < (k : ℤ)) (f : Newform N (k : ℤ)) [NeZero (p ^ m)] : ℂ :=
  ((primitiveCharactersPrimePow p m).card : ℂ)⁻¹ *
    ∑ ψ ∈ primitiveCharactersPrimePow p m,
      ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm ((k : ℂ) / 2)

private lemma norm_dirichletChar_of_isUnit {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {x : ZMod M} (hx : IsUnit x) : ‖χ x‖ = 1 := by
  have hpow : (χ x) ^ Fintype.card (ZMod M)ˣ = 1 := by
    rw [← hx.unit_spec, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
      Units.val_one, map_one]
  have hn : ‖χ x‖ ^ Fintype.card (ZMod M)ˣ = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn

private lemma rohrlich_first_tail_bound {p N j m : ℕ} [NeZero N] (hp : p.Prime)
    (hm2 : 2 ≤ m) [NeZero (p ^ m)] (f : Newform N ((2 * j : ℕ) : ℤ))
    {Cf : ℝ} (hCf_pos : 0 < Cf)
    (hCf : ∀ n : ℕ, 1 ≤ n →
      ‖(qExpansion 1 f.toCuspForm).coeff n‖ ≤ Cf * (n : ℝ) ^ (((2 * j : ℕ) : ℝ) / 2 - 1 / 8)) :
    let N₀ : ℕ := ordCompl[p] N
    let L : ℕ := N₀ * (p ^ m) ^ 2
    let Y : ℝ := (p : ℝ) ^ (-(m : ℝ) / 16)
    let Pset := primitiveCharactersPrimePow p m
    ‖∑' n : ℕ, if n ≤ 1 then (0 : ℂ) else
      ((Pset.card : ℂ)⁻¹ * ∑ ψ ∈ Pset, ψ n) *
        ((qExpansion 1 f.toCuspForm).coeff n / ((n : ℂ) ^ j) *
          (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ))‖ ≤
    (3 * Cf * (2 : ℝ) ^ j * (p : ℝ) ^ (9 / 8 : ℝ) * Real.sqrt N₀ / Real.pi) *
      ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m := by
  intro N₀ L Y Pset
  have hN0_pos : 0 < N₀ := Nat.ordCompl_pos p (NeZero.ne N)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := mod_cast hp.two_le
  have hN0_sqrt_pos : (0 : ℝ) < Real.sqrt N₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN0_pos)
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  have hr1 : 1 ≤ r := by omega
  have _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hPset_card : Pset.card = (p - 1) * Nat.totient (p ^ r) := by
    have hc := card_primitive_dirichletCharacter_primePow hp hm2
    dsimp only [Pset]
    rw [hc, hr_eq, Nat.add_sub_cancel]
  have hL_pos : 0 < L := Nat.mul_pos hN0_pos (pow_pos (pow_pos hp.pos m) 2)
  have hsqrtL : Real.sqrt L = Real.sqrt N₀ * ((p ^ m : ℕ) : ℝ) := by
    dsimp only [L]
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg N₀),
      Real.sqrt_sq (by positivity)]
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL_pos)
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hp_pos _
  let C_tail : ℝ := 3 * Cf * (2 : ℝ) ^ j * (p : ℝ) ^ (9 / 8 : ℝ) * Real.sqrt N₀ / Real.pi
  let u : ℕ → ℂ := fun n ↦ if n ≤ 1 then (0 : ℂ) else
    ((Pset.card : ℂ)⁻¹ * ∑ ψ ∈ Pset, ψ n) *
      ((qExpansion 1 f.toCuspForm).coeff n / ((n : ℂ) ^ j) *
        (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ))
  let φ : ℕ → ℕ := fun t ↦ 1 + (t + 1) * p ^ r
  have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ by
    dsimp only [φ] at h
    have h1 : (t₁ + 1) * p ^ r = (t₂ + 1) * p ^ r := by omega
    have h2 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos r) h1
    omega
  have hsupp : Function.support u ⊆ Set.range φ := by
    intro n hn
    by_contra hnot
    apply hn
    by_cases hle1 : n ≤ 1
    · simp [u, hle1]
    · have hne1_r : (n : ZMod (p ^ r)) ≠ 1 := by
        intro h1
        have hsub0 : ((n - 1 : ℕ) : ZMod (p ^ r)) = 0 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), h1, Nat.cast_one, sub_self]
        have hdvd := (ZMod.natCast_eq_zero_iff (n - 1) (p ^ r)).mp hsub0
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 1 ≤ q := by
          rcases eq_or_ne q 0 with rfl | hq0 <;> omega
        refine hnot ⟨q - 1, ?_⟩
        dsimp only [φ]
        rw [Nat.sub_add_cancel hq_pos]
        have : q * p ^ r = n - 1 := by linarith [mul_comm (p ^ r) q]
        omega
      have hne1_m : (n : ZMod (p ^ m)) ≠ 1 := by
        intro hm1
        apply hne1_r
        have hcast := congrArg (ZMod.castHom (pow_dvd_pow p (by omega : r ≤ m)) (ZMod (p ^ r)))
          hm1
        simpa only [map_natCast, map_one] using hcast
      have hchar0 : ∑ ψ ∈ Pset, ψ n = 0 := by
        subst hr_eq
        have hsc := sum_primitive_dirichletCharacter_primePow hp hr1 (n : ZMod (p ^ (r + 1)))
        dsimp only [Pset]
        rw [hsc, ite_eq_right_iff.mpr (fun h ↦ absurd h hne1_m)]
        have hcast_n : ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))
            (n : ZMod (p ^ (r + 1))) = (n : ZMod (p ^ r)) := map_natCast _ n
        rw [hcast_n, ite_eq_right_iff.mpr (fun h ↦ absurd h hne1_r), sub_self]
      simp [u, hle1, hchar0]
  have htsum_eq : ∑' n : ℕ, u n = ∑' t : ℕ, u (φ t) :=
    (hφ_inj.tsum_eq hsupp).symm
  let αm : ℝ := Real.pi * Y / ((p : ℝ) * Real.sqrt N₀)
  have hαm_pos : 0 < αm := by positivity
  have hchar_le3 : ∀ n : ℕ, ‖(Pset.card : ℂ)⁻¹ * ∑ ψ ∈ Pset, ψ n‖ ≤ 3 := fun n ↦ by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ ψ ∈ Pset, ψ n‖ ≤
        (Nat.totient (p ^ m) : ℝ) + (Nat.totient (p ^ r) : ℝ) := by
      subst hr_eq
      have hsc := sum_primitive_dirichletCharacter_primePow hp hr1 (n : ZMod (p ^ (r + 1)))
      dsimp only [Pset]
      rw [hsc]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
        (split_ifs <;> simp)
    have htot_m : Nat.totient (p ^ m) = p * Nat.totient (p ^ r) := by
      rw [hr_eq, Nat.totient_prime_pow hp (Nat.succ_pos r), Nat.totient_prime_pow hp hr1,
        Nat.succ_sub_one]
      have hpow : p ^ r = p * p ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
      rw [hpow, mul_assoc]
    have htot_pos : (0 : ℝ) < (Nat.totient (p ^ r) : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos hp.pos r))
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    calc (Pset.card : ℝ)⁻¹ * ‖∑ ψ ∈ Pset, ψ n‖
        ≤ (Pset.card : ℝ)⁻¹ * ((Nat.totient (p ^ m) : ℝ) + (Nat.totient (p ^ r) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((p : ℝ) - 1) * (Nat.totient (p ^ r) : ℝ))⁻¹ *
          ((p : ℝ) * (Nat.totient (p ^ r) : ℝ) + (Nat.totient (p ^ r) : ℝ)) := by
          rw [hPset_card, htot_m, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one]
      _ ≤ 3 := by
          rw [mul_inv]
          field_simp [htot_pos.ne', hp1_pos.ne']
          linarith
  have hterm_bd : ∀ t : ℕ, ‖u (φ t)‖ ≤
      (3 * Cf * (2 : ℝ) ^ j * ((p ^ r : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) *
        Real.exp (-(αm * ((t + 1 : ℕ) : ℝ))) := fun t ↦ by
    have hφ_ge2 : 2 ≤ φ t := by
      dsimp only [φ]
      have hpr : 1 ≤ p ^ r := pow_pos hp.pos r
      nlinarith
    have hφ_nle1 : ¬ φ t ≤ 1 := by omega
    have hφ_pos : (0 : ℝ) < (φ t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpr_le_φ : ((p ^ r : ℕ) : ℝ) ≤ (φ t : ℝ) := by
      dsimp only [φ]
      have : p ^ r ≤ 1 + (t + 1) * p ^ r := by nlinarith [pow_pos hp.pos r]
      exact_mod_cast this
    have han : ‖(qExpansion 1 f.toCuspForm).coeff (φ t) / ((φ t : ℂ) ^ j)‖ ≤
        Cf * ((p ^ r : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have h1 := hCf (φ t) (by omega)
      have hre : ((2 * j : ℕ) : ℝ) / 2 - 1 / 8 = (j : ℝ) - 1 / 8 := by push_cast; ring
      rw [hre] at h1
      have hdiv : ((φ t : ℝ) ^ ((j : ℝ) - 1 / 8)) / ((φ t : ℝ) ^ j) =
          (φ t : ℝ) ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_natCast (φ t : ℝ) j, ← Real.rpow_sub hφ_pos]; congr 1; ring
      calc ‖(qExpansion 1 f.toCuspForm).coeff (φ t)‖ / ((φ t : ℝ) ^ j)
          ≤ (Cf * (φ t : ℝ) ^ ((j : ℝ) - 1 / 8)) / ((φ t : ℝ) ^ j) := by gcongr
        _ = Cf * (φ t : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [mul_div_assoc, hdiv]
        _ ≤ Cf * ((p ^ r : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
              (Nat.cast_pos.mpr (pow_pos hp.pos r)) hpr_le_φ (by norm_num)) hCf_pos.le
    have hW_bd : centralExpWeight j (2 * Real.pi * (φ t : ℝ) * Y / Real.sqrt L) ≤
        (2 : ℝ) ^ j * Real.exp (-(αm * ((t + 1 : ℕ) : ℝ))) := by
      refine (centralExpWeight_le_two_pow_mul_exp j (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      rw [neg_div, neg_le_neg_iff, hsqrtL, hr_eq, pow_succ', Nat.cast_mul]
      dsimp only [αm, φ]
      push_cast
      rw [div_div, le_div_iff₀ (by positivity)]
      have hleft : Real.pi * Y / ((p : ℝ) * Real.sqrt N₀) * ((t : ℝ) + 1) *
          (Real.sqrt N₀ * ((p : ℝ) * (p : ℝ) ^ r) * 2) =
          2 * Real.pi * (((t : ℝ) + 1) * (p : ℝ) ^ r) * Y := by
        field_simp [hp_pos.ne', hN0_sqrt_pos.ne']
      rw [hleft]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le) hY_pos.le
    dsimp only [u]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hφ_nle1), norm_mul,
      norm_mul _ (centralExpWeight j (2 * Real.pi * (φ t : ℝ) * Y / Real.sqrt L) : ℂ),
      Complex.norm_real, Real.norm_of_nonneg (centralExpWeight_nonneg j (by positivity))]
    calc ‖(Pset.card : ℂ)⁻¹ * ∑ ψ ∈ Pset, ψ (φ t)‖ *
          (‖(qExpansion 1 f.toCuspForm).coeff (φ t) / ((φ t : ℂ) ^ j)‖ *
            centralExpWeight j (2 * Real.pi * (φ t : ℝ) * Y / Real.sqrt L))
        ≤ 3 * ((Cf * ((p ^ r : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) *
            ((2 : ℝ) ^ j * Real.exp (-(αm * ((t + 1 : ℕ) : ℝ))))) :=
          mul_le_mul (hchar_le3 (φ t))
            (mul_le_mul han hW_bd (centralExpWeight_nonneg j (by positivity)) (by positivity))
            (mul_nonneg (norm_nonneg _) (centralExpWeight_nonneg j (by positivity))) (by norm_num)
      _ = (3 * Cf * (2 : ℝ) ^ j * ((p ^ r : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) *
            Real.exp (-(αm * ((t + 1 : ℕ) : ℝ))) := by ring
  have hsum_dom : Summable fun t : ℕ ↦
      (3 * Cf * (2 : ℝ) ^ j * ((p ^ r : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) *
        Real.exp (-(αm * ((t + 1 : ℕ) : ℝ))) := by
    have hcongr : ∀ t : ℕ, Real.exp (-(αm * ((t + 1 : ℕ) : ℝ))) =
        Real.exp (-αm) * (Real.exp (-αm)) ^ t := fun t ↦ by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    simp_rw [hcongr]
    exact ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hαm_pos))).mul_left _).mul_left _
  have hexp_pow : ((p ^ r : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) * αm⁻¹ =
      (p : ℝ) ^ (9 / 8 : ℝ) * Real.sqrt N₀ / Real.pi * ((p : ℝ) ^ (-(1 / 16 : ℝ))) ^ m := by
    dsimp only [αm, Y]
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) r, ← Real.rpow_mul hp_pos.le,
      inv_div,
      show (p : ℝ) ^ ((r : ℝ) * -(1 / 8 : ℝ)) *
          ((p : ℝ) * Real.sqrt N₀ / (Real.pi * (p : ℝ) ^ (-(m : ℝ) / 16))) =
        ((p : ℝ) ^ ((r : ℝ) * -(1 / 8 : ℝ)) * (p : ℝ) ^ (1 : ℝ) /
          (p : ℝ) ^ (-(m : ℝ) / 16)) * (Real.sqrt N₀ / Real.pi) by
          rw [Real.rpow_one]; ring,
      ← Real.rpow_add hp_pos, ← Real.rpow_sub hp_pos,
      ← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 16 : ℝ))) m, ← Real.rpow_mul hp_pos.le,
      show (p : ℝ) ^ (9 / 8 : ℝ) * Real.sqrt N₀ / Real.pi *
          (p : ℝ) ^ (-(1 / 16 : ℝ) * (m : ℝ)) =
        ((p : ℝ) ^ (9 / 8 : ℝ) * (p : ℝ) ^ (-(1 / 16 : ℝ) * (m : ℝ))) *
          (Real.sqrt N₀ / Real.pi) by ring,
      ← Real.rpow_add hp_pos]
    congr 2
    have hrm : (r : ℝ) = (m : ℝ) - 1 := by
      have : (m : ℝ) = (r : ℝ) + 1 := by exact_mod_cast hr_eq
      linarith
    rw [hrm]; ring
  have hpow16_le32 : ((p : ℝ) ^ (-(1 / 16 : ℝ))) ^ m ≤ ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m :=
    pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) m
  change ‖∑' n : ℕ, u n‖ ≤ C_tail * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m
  rw [htsum_eq]
  calc ‖∑' t : ℕ, u (φ t)‖
      ≤ ∑' t : ℕ, ‖u (φ t)‖ := norm_tsum_le_tsum_norm (hsum_dom.of_norm_bounded hterm_bd).norm
    _ ≤ ∑' t : ℕ, (3 * Cf * (2 : ℝ) ^ j * ((p ^ r : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) *
          Real.exp (-(αm * ((t + 1 : ℕ) : ℝ))) :=
        Summable.tsum_le_tsum hterm_bd (hsum_dom.of_norm_bounded hterm_bd).norm hsum_dom
    _ = (3 * Cf * (2 : ℝ) ^ j * ((p ^ r : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) *
          ∑' t : ℕ, Real.exp (-(αm * ((t + 1 : ℕ) : ℝ))) := tsum_mul_left
    _ ≤ (3 * Cf * (2 : ℝ) ^ j * ((p ^ r : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) * αm⁻¹ :=
        mul_le_mul_of_nonneg_left (tsum_exp_neg_succ_le_inv hαm_pos) (by positivity)
    _ = C_tail * ((p : ℝ) ^ (-(1 / 16 : ℝ))) ^ m := by
        rw [mul_assoc, hexp_pow]; dsimp only [C_tail]; ring
    _ ≤ C_tail * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m :=
        mul_le_mul_of_nonneg_left hpow16_le32 (by positivity)

private lemma rohrlich_dual_sum_bound {p N j m : ℕ} [NeZero N] (hp : p.Prime)
    (hm_2e : max 2 (2 * N.factorization p) ≤ m) [NeZero (p ^ m)]
    (f : Newform N ((2 * j : ℕ) : ℤ)) {Cg : ℝ}
    (hsum_gR : Summable fun n : ℕ ↦
      ‖(qExpansion 1 (coprimeAtkinLehnerCompanion hp f.toCuspForm)).coeff n‖ / ((n : ℝ) ^ j) *
        centralExpWeight j ((n : ℝ) / ((p : ℝ) ^ (-(m : ℝ) / 16) *
          Real.sqrt ((ordCompl[p] N * (p ^ m) ^ 2 : ℕ) : ℝ) / (2 * Real.pi))))
    (hbd_gR : (∑' n : ℕ,
      ‖(qExpansion 1 (coprimeAtkinLehnerCompanion hp f.toCuspForm)).coeff n‖ / ((n : ℝ) ^ j) *
        centralExpWeight j ((n : ℝ) / ((p : ℝ) ^ (-(m : ℝ) / 16) *
          Real.sqrt ((ordCompl[p] N * (p ^ m) ^ 2 : ℕ) : ℝ) / (2 * Real.pi)))) ≤
      Cg * Real.sqrt (2 * ((p : ℝ) ^ (-(m : ℝ) / 16) *
        Real.sqrt ((ordCompl[p] N * (p ^ m) ^ 2 : ℕ) : ℝ) / (2 * Real.pi)))) :
    let N₀ : ℕ := ordCompl[p] N
    let e : ℕ := N.factorization p
    let g₀ := coprimeAtkinLehnerCompanion hp f.toCuspForm
    let ηLift : DirichletCharacter ℂ (p ^ m) :=
      DirichletCharacter.changeLevel (pow_dvd_pow p (by omega : e ≤ m))
        (nebentypusPrimePart hp f.χ)
    let Xm : ℝ := (p : ℝ) ^ (-(m : ℝ) / 16) * Real.sqrt ((N₀ * (p ^ m) ^ 2 : ℕ) : ℝ) /
      (2 * Real.pi)
    let Pset := primitiveCharactersPrimePow p m
    ‖∑' n : ℕ, (-1 : ℂ) ^ j * ((qExpansion 1 g₀).coeff n / ((n : ℂ) ^ j) *
        (centralExpWeight j ((n : ℝ) / Xm) : ℂ)) *
      ((Pset.card : ℂ)⁻¹ *
        ∑ ψ ∈ Pset, twistedFrickeScalar hp (by omega) f.χ ψ * (ψ⁻¹ * ηLift⁻¹) n)‖ ≤
    (8 * Real.sqrt p * Cg * Real.sqrt (Real.sqrt N₀ / Real.pi)) *
      ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m := by
  intro N₀ e g₀ ηLift Xm Pset
  have hem : e ≤ m := by omega
  have hN0_pos : 0 < N₀ := Nat.ordCompl_pos p (NeZero.ne N)
  have hN0_cop : Nat.Coprime N₀ p := (Nat.coprime_ordCompl hp (NeZero.ne N)).symm
  have _ : NeZero N₀ := ⟨hN0_pos.ne'⟩
  have _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsqrtL : Real.sqrt ((N₀ * (p ^ m) ^ 2 : ℕ) : ℝ) = Real.sqrt N₀ * ((p ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg N₀),
      Real.sqrt_sq (by positivity)]
  have hXm_eq : Xm = Real.sqrt N₀ / (2 * Real.pi) * (p : ℝ) ^ (15 * (m : ℝ) / 16) := by
    dsimp only [Xm]
    rw [hsqrtL, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) m,
      show (p : ℝ) ^ (-(m : ℝ) / 16) * (Real.sqrt N₀ * (p : ℝ) ^ (m : ℝ)) / (2 * Real.pi) =
        Real.sqrt N₀ / (2 * Real.pi) * ((p : ℝ) ^ (-(m : ℝ) / 16) * (p : ℝ) ^ (m : ℝ)) by ring,
      ← Real.rpow_add hp_pos]
    congr 2; ring
  have hXm_pos : 0 < Xm := by rw [hXm_eq]; positivity
  let χ₀ : DirichletCharacter ℂ N₀ := nebentypusCoprimePart hp f.χ
  let ηp : DirichletCharacter ℂ (p ^ e) := nebentypusPrimePart hp f.χ
  let C_dual : ℝ := 8 * Real.sqrt p * Cg * Real.sqrt (Real.sqrt N₀ / Real.pi)
  have hconst_norm : ‖χ₀ (-((p ^ m : ℕ) : ZMod N₀)) * ηp (-((N₀ : ℕ) : ZMod (p ^ e)))‖ = 1 := by
    have hu1 : IsUnit (-((p ^ m : ℕ) : ZMod N₀)) :=
      ((ZMod.isUnit_iff_coprime (p ^ m) N₀).mpr (hN0_cop.symm.pow_left m)).neg
    have hu2 : IsUnit (-((N₀ : ℕ) : ZMod (p ^ e))) :=
      ((ZMod.isUnit_iff_coprime N₀ (p ^ e)).mpr (hN0_cop.pow_right e)).neg
    rw [norm_mul, norm_dirichletChar_of_isUnit χ₀ hu1, norm_dirichletChar_of_isUnit ηp hu2,
      mul_one]
  have hgauss_bd : ∀ n : ℕ,
      ‖(Pset.card : ℂ)⁻¹ * ∑ ψ ∈ Pset, twistedFrickeScalar hp hem f.χ ψ * (ψ⁻¹ * ηLift⁻¹) n‖ ≤
        8 * Real.sqrt p / Real.sqrt ((p ^ m : ℕ) : ℝ) := fun n ↦ by
    have hfactor : (Pset.card : ℂ)⁻¹ *
          ∑ ψ ∈ Pset, twistedFrickeScalar hp hem f.χ ψ * (ψ⁻¹ * ηLift⁻¹) n =
        (χ₀ (-((p ^ m : ℕ) : ZMod N₀)) * ηp (-((N₀ : ℕ) : ZMod (p ^ e)))) *
          ((Pset.card : ℂ)⁻¹ *
            ∑ ψ ∈ Pset, ψ N₀ * ψ⁻¹ n * (ηp (n : ZMod (p ^ e)))⁻¹ *
              (gaussSum ψ ZMod.stdAddChar *
                gaussSum (ψ * ηLift) ZMod.stdAddChar / ((p ^ m : ℕ) : ℂ))) := by
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [twistedFrickeScalar_def, MulChar.mul_apply]
      by_cases hnp : Nat.Coprime n p
      · have hun : IsUnit (n : ZMod (p ^ m)) :=
          (ZMod.isUnit_iff_coprime n (p ^ m)).mpr (hnp.pow_right m)
        have hηLift_inv : ηLift⁻¹ (n : ZMod (p ^ m)) = (ηp (n : ZMod (p ^ e)))⁻¹ := by
          have hne : ηLift (n : ZMod (p ^ m)) ≠ 0 := MulChar.apply_ne_zero_iff.mpr hun
          have hηeq : ηLift (n : ZMod (p ^ m)) = ηp (n : ZMod (p ^ e)) := by
            rw [← hun.unit_spec]
            dsimp only [ηLift]
            rw [DirichletCharacter.changeLevel_eq_cast_of_dvd ηp (pow_dvd_pow p hem) hun.unit,
              hun.unit_spec, ZMod.cast_natCast (pow_dvd_pow p hem)]
          refine mul_right_cancel₀ hne ?_
          rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hun, hηeq,
            inv_mul_cancel₀ (hηeq ▸ hne)]
        rw [hηLift_inv]; ring
      · have hnu : ¬ IsUnit (n : ZMod (p ^ m)) := by
          rw [ZMod.isUnit_iff_coprime]
          exact fun hc ↦ hnp (hc.of_dvd_right (dvd_pow_self p (by omega)))
        rw [MulChar.map_nonunit ψ⁻¹ hnu]
        ring
    rw [hfactor, norm_mul, hconst_norm, one_mul]
    exact primitive_average_twistedGauss_norm_le hp hm_2e ηp hN0_cop n
  have hterm_bd : ∀ n : ℕ,
      ‖(-1 : ℂ) ^ j * ((qExpansion 1 g₀).coeff n / ((n : ℂ) ^ j) *
          (centralExpWeight j ((n : ℝ) / Xm) : ℂ)) *
        ((Pset.card : ℂ)⁻¹ *
          ∑ ψ ∈ Pset, twistedFrickeScalar hp hem f.χ ψ * (ψ⁻¹ * ηLift⁻¹) n)‖ ≤
      (8 * Real.sqrt p / Real.sqrt ((p ^ m : ℕ) : ℝ)) *
        (‖(qExpansion 1 g₀).coeff n‖ / ((n : ℝ) ^ j) *
          centralExpWeight j ((n : ℝ) / Xm)) := fun n ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_div,
      norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (centralExpWeight_nonneg j (by positivity)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hgauss_bd n)
      (mul_nonneg (div_nonneg (norm_nonneg _) (by positivity))
        (centralExpWeight_nonneg j (by positivity)))
  have hdom_sum : Summable fun n : ℕ ↦
      (8 * Real.sqrt p / Real.sqrt ((p ^ m : ℕ) : ℝ)) *
        (‖(qExpansion 1 g₀).coeff n‖ / ((n : ℝ) ^ j) * centralExpWeight j ((n : ℝ) / Xm)) :=
    hsum_gR.mul_left _
  have hsqrt_2Xm : Real.sqrt (2 * Xm) =
      Real.sqrt (Real.sqrt N₀ / Real.pi) * (p : ℝ) ^ (15 * (m : ℝ) / 32) := by
    rw [hXm_eq, show 2 * (Real.sqrt N₀ / (2 * Real.pi) * (p : ℝ) ^ (15 * (m : ℝ) / 16)) =
      (Real.sqrt N₀ / Real.pi) * (p : ℝ) ^ (15 * (m : ℝ) / 16) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le]
    congr 2; ring
  have hpow_32 : (p : ℝ) ^ (15 * (m : ℝ) / 32) / Real.sqrt ((p ^ m : ℕ) : ℝ) =
      ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m := by
    rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) m,
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_sub hp_pos,
      ← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 32 : ℝ))) m, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  calc ‖∑' n : ℕ, (-1 : ℂ) ^ j * ((qExpansion 1 g₀).coeff n / ((n : ℂ) ^ j) *
          (centralExpWeight j ((n : ℝ) / Xm) : ℂ)) *
        ((Pset.card : ℂ)⁻¹ *
          ∑ ψ ∈ Pset, twistedFrickeScalar hp hem f.χ ψ * (ψ⁻¹ * ηLift⁻¹) n)‖
      ≤ ∑' n : ℕ, ‖(-1 : ℂ) ^ j * ((qExpansion 1 g₀).coeff n / ((n : ℂ) ^ j) *
          (centralExpWeight j ((n : ℝ) / Xm) : ℂ)) *
        ((Pset.card : ℂ)⁻¹ *
          ∑ ψ ∈ Pset, twistedFrickeScalar hp hem f.χ ψ * (ψ⁻¹ * ηLift⁻¹) n)‖ :=
        norm_tsum_le_tsum_norm (hdom_sum.of_norm_bounded hterm_bd).norm
    _ ≤ ∑' n : ℕ, (8 * Real.sqrt p / Real.sqrt ((p ^ m : ℕ) : ℝ)) *
          (‖(qExpansion 1 g₀).coeff n‖ / ((n : ℝ) ^ j) * centralExpWeight j ((n : ℝ) / Xm)) :=
        Summable.tsum_le_tsum hterm_bd (hdom_sum.of_norm_bounded hterm_bd).norm hdom_sum
    _ = (8 * Real.sqrt p / Real.sqrt ((p ^ m : ℕ) : ℝ)) *
          ∑' n : ℕ, ‖(qExpansion 1 g₀).coeff n‖ / ((n : ℝ) ^ j) *
            centralExpWeight j ((n : ℝ) / Xm) := tsum_mul_left
    _ ≤ (8 * Real.sqrt p / Real.sqrt ((p ^ m : ℕ) : ℝ)) * (Cg * Real.sqrt (2 * Xm)) :=
        mul_le_mul_of_nonneg_left hbd_gR (by positivity)
    _ = C_dual * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m := by
        rw [hsqrt_2Xm, ← hpow_32]; dsimp only [C_dual]; ring

/-- **Rohrlich's Central-Point Primitive Cyclotomic Average Convergence** (Rohrlich 1984,
*Invent. Math.* **75**, 409--423): for every prime $p$ (including $p \mid N$ and $p = 2$), level
$N \ge 1$, even weight $k \ge 2$, and normalized cuspidal newform $f \in \mathrm{Newform}(N, k)$,
the primitive cyclotomic central-point average converges to $1$ as $m \to \infty$. -/
theorem rohrlichCentralPrimitiveAverage_tendsto_one {p N k : ℕ} [NeZero N] (hp : p.Prime)
    (hk : 2 ≤ k) (hk_even : Even k) (hk0 : 0 < (k : ℤ)) (f : Newform N (k : ℤ)) :
    Tendsto (fun m : ℕ ↦
      have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      rohrlichCentralPrimitiveAverage p m hk0 f) atTop (𝓝 1) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 2 * j := by obtain ⟨j, rfl⟩ := hk_even; exact ⟨j, by omega⟩
  have hj : 1 ≤ j := by omega
  have hkj_div : (((2 * j : ℕ) : ℂ) / 2) = (j : ℂ) := by push_cast; ring
  let N₀ : ℕ := ordCompl[p] N
  let e : ℕ := N.factorization p
  have hN0_pos : 0 < N₀ := Nat.ordCompl_pos p (NeZero.ne N)
  have _hN0_cop : Nat.Coprime N₀ p := (Nat.coprime_ordCompl hp (NeZero.ne N)).symm
  have _ : NeZero N₀ := ⟨hN0_pos.ne'⟩
  have _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let g₀ := coprimeAtkinLehnerCompanion hp f.toCuspForm
  let ηp : DirichletCharacter ℂ (p ^ e) := nebentypusPrimePart hp f.χ
  let _χ₀ : DirichletCharacter ℂ N₀ := nebentypusCoprimePart hp f.χ
  obtain ⟨Cf, hCf_pos, hCf⟩ := rankin_newform_qExpansion_coeff_bound hk f
  obtain ⟨Cg, _hCg_pos, hCg⟩ := cuspForm_dyadic_weighted_sum_bound (N := N) (k := 2 * j) (j := j)
    rfl g₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := mod_cast hp.two_le
  have hN0_sqrt_pos : (0 : ℝ) < Real.sqrt N₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN0_pos)
  have hN0_sqrt_ge1 : (1 : ℝ) ≤ Real.sqrt N₀ := Real.one_le_sqrt.mpr (mod_cast hN0_pos)
  have hp_rpow_lt : (p : ℝ) ^ (-(1 / 32 : ℝ)) < 1 := by
    have hlt : (1 : ℝ) < (p : ℝ) := by linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hlt (by norm_num)
  have hp_rpow_nn : 0 ≤ (p : ℝ) ^ (-(1 / 32 : ℝ)) := by positivity
  -- Threshold m₁ so that X_m = (√N₀ / (2π)) * p^(15 m / 16) ≥ 1
  have hX_eventually : ∀ᶠ m : ℕ in atTop,
      1 ≤ Real.sqrt N₀ / (2 * Real.pi) * (p : ℝ) ^ (15 * (m : ℝ) / 16) := by
    have hlim : Tendsto (fun m : ℕ ↦ ((p : ℝ) ^ (15 / 16 : ℝ)) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt
        (Real.one_lt_rpow (by linarith : (1 : ℝ) < (p : ℝ)) (by norm_num))
    filter_upwards
      [(hlim.const_mul_atTop (div_pos hN0_sqrt_pos Real.two_pi_pos)).eventually_ge_atTop (1 : ℝ)]
      with m hm
    have heq : (p : ℝ) ^ (15 * (m : ℝ) / 16) = ((p : ℝ) ^ (15 / 16 : ℝ)) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; ring
    rwa [heq]
  -- Explicit constant C_tot bounding ‖avg_m - 1‖ ≤ C_tot * (p^(-1/32))^m for all large m
  let C_main : ℝ := 2 * Real.pi
  let C_tail : ℝ := 3 * Cf * (2 : ℝ) ^ j * (p : ℝ) ^ (9 / 8 : ℝ) * Real.sqrt N₀ / Real.pi
  let C_dual : ℝ := 8 * Real.sqrt p * Cg * Real.sqrt (Real.sqrt N₀ / Real.pi)
  let C_tot : ℝ := C_main + C_tail + C_dual
  have hlim_zero : Tendsto (fun m : ℕ ↦ C_tot * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp_rpow_nn hp_rpow_lt).const_mul C_tot
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim_zero
  filter_upwards [eventually_ge_atTop (max 2 (2 * e + 2)), hX_eventually] with m hm hXm
  have hm_ram : max 2 (N.factorization p + 1) ≤ m := by omega
  have hm_2e : max 2 (2 * e) ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hem : e ≤ m := by omega
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  have _hr1 : 1 ≤ r := by omega
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let Pset := primitiveCharactersPrimePow p m
  have hPset_card : Pset.card = (p - 1) * Nat.totient (p ^ r) := by
    have hc := card_primitive_dirichletCharacter_primePow hp hm2
    dsimp only [Pset]
    rw [hc, hr_eq, Nat.add_sub_cancel]
  have hPset_pos : 0 < Pset.card := by
    rw [hPset_card]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.totient_pos.mpr (pow_pos hp.pos r))
  have hPset_ne : (Pset.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hPset_pos.ne'
  let L : ℕ := N₀ * (p ^ m) ^ 2
  have hL_pos : 0 < L := Nat.mul_pos hN0_pos (pow_pos (pow_pos hp.pos m) 2)
  have hsqrtL : Real.sqrt L = Real.sqrt N₀ * ((p ^ m : ℕ) : ℝ) := by
    dsimp only [L]
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg N₀),
      Real.sqrt_sq (by positivity)]
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL_pos)
  let Y : ℝ := (p : ℝ) ^ (-(m : ℝ) / 16)
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hp_pos _
  have hY_le1 : Y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (by norm_num))
  let ηLift : DirichletCharacter ℂ (p ^ m) := DirichletCharacter.changeLevel (pow_dvd_pow p hem) ηp
  -- Summability of both AFE series for each primitive ψ
  have hsum_A : ∀ ψ : DirichletCharacter ℂ (p ^ m),
      Summable fun n : ℕ ↦ (qExpansion 1 f.toCuspForm).coeff n * ψ n / ((n : ℂ) ^ j) *
        (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ) := fun ψ ↦ by
    let rA : ℝ := Real.exp (-(Real.pi * Y / Real.sqrt L))
    have hrA_nn : 0 ≤ rA := (Real.exp_pos _).le
    have hrA_lt : rA < 1 := Real.exp_lt_one_iff.mpr (by
      rw [neg_lt_zero]; exact div_pos (mul_pos Real.pi_pos hY_pos) hsqrtL_pos)
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (Cf * (2 : ℝ) ^ j) * rA ^ n)
      ((summable_geometric_of_lt_one hrA_nn hrA_lt).mul_left _) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · have ha0 : (qExpansion 1 f.toCuspForm).coeff 0 = 0 :=
        CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
          (TauCeti.one_mem_strictPeriods_Gamma1_map N)
      rw [ha0, zero_mul, zero_div, zero_mul, norm_zero]
      positivity
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hψ_le : ‖ψ n‖ ≤ 1 := by
        by_cases hu : IsUnit (n : ZMod (p ^ m))
        · rw [norm_dirichletChar_of_isUnit ψ hu]
        · rw [MulChar.map_nonunit ψ hu, norm_zero]; exact zero_le_one
      have han_le : ‖(qExpansion 1 f.toCuspForm).coeff n‖ / ((n : ℝ) ^ j) ≤ Cf := by
        have h1 := hCf n hn1
        have hre : ((2 * j : ℕ) : ℝ) / 2 - 1 / 8 = (j : ℝ) - 1 / 8 := by push_cast; ring
        rw [hre] at h1
        have hdiv : ((n : ℝ) ^ ((j : ℝ) - 1 / 8)) / ((n : ℝ) ^ j) = (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) j, ← Real.rpow_sub hn_pos]; congr 1; ring
        calc ‖(qExpansion 1 f.toCuspForm).coeff n‖ / ((n : ℝ) ^ j)
            ≤ (Cf * (n : ℝ) ^ ((j : ℝ) - 1 / 8)) / ((n : ℝ) ^ j) := by gcongr
          _ = Cf * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [mul_div_assoc, hdiv]
          _ ≤ Cf * 1 := mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (mod_cast hn1) (by norm_num)) hCf_pos.le
          _ = Cf := mul_one _
      have hW := centralExpWeight_le_two_pow_mul_exp j
        (x := 2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) (by positivity)
      have hexp : Real.exp (-(2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) / 2) = rA ^ n := by
        dsimp only [rA]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp] at hW
      rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (centralExpWeight_nonneg j (by positivity))]
      calc ‖(qExpansion 1 f.toCuspForm).coeff n‖ * ‖ψ n‖ / (n : ℝ) ^ j *
            centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L)
          ≤ (‖(qExpansion 1 f.toCuspForm).coeff n‖ * 1 / (n : ℝ) ^ j) * ((2 : ℝ) ^ j * rA ^ n) :=
            mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hψ_le (norm_nonneg _)) (by positivity))
              hW (centralExpWeight_nonneg j (by positivity)) (by positivity)
        _ ≤ Cf * ((2 : ℝ) ^ j * rA ^ n) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right han_le (by positivity)
        _ = (Cf * (2 : ℝ) ^ j) * rA ^ n := by ring
  let Xm : ℝ := Y * Real.sqrt L / (2 * Real.pi)
  have hXm_eq : Xm = Real.sqrt N₀ / (2 * Real.pi) * (p : ℝ) ^ (15 * (m : ℝ) / 16) := by
    dsimp only [Xm, Y]
    rw [hsqrtL, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) m,
      show (p : ℝ) ^ (-(m : ℝ) / 16) * (Real.sqrt N₀ * (p : ℝ) ^ (m : ℝ)) / (2 * Real.pi) =
        Real.sqrt N₀ / (2 * Real.pi) * ((p : ℝ) ^ (-(m : ℝ) / 16) * (p : ℝ) ^ (m : ℝ)) by ring,
      ← Real.rpow_add hp_pos]
    congr 2; ring
  have hXm_ge1 : 1 ≤ Xm := hXm_eq ▸ hXm
  have _hXm_pos : 0 < Xm := lt_of_lt_of_le zero_lt_one hXm_ge1
  have harg_Xm : ∀ n : ℕ, 2 * Real.pi * (n : ℝ) / (Y * Real.sqrt L) = (n : ℝ) / Xm := fun n ↦ by
    dsimp only [Xm]
    field_simp [Real.two_pi_pos.ne', hY_pos.ne', hsqrtL_pos.ne']
  obtain ⟨hsum_gR, hbd_gR⟩ := hCg hXm_ge1
  have hsum_B : ∀ ψ : DirichletCharacter ℂ (p ^ m),
      Summable fun n : ℕ ↦
        (-1 : ℂ) ^ j * twistedFrickeScalar hp hem f.χ ψ *
          ((qExpansion 1 g₀).coeff n * (ψ⁻¹ * ηLift⁻¹) n / ((n : ℂ) ^ j) *
            (centralExpWeight j (2 * Real.pi * (n : ℝ) / (Y * Real.sqrt L)) : ℂ)) := fun ψ ↦ by
    refine Summable.of_norm_bounded
      (g := fun n : ℕ ↦ ‖twistedFrickeScalar hp hem f.χ ψ‖ *
        (‖(qExpansion 1 g₀).coeff n‖ / ((n : ℝ) ^ j) * centralExpWeight j ((n : ℝ) / Xm)))
      (hsum_gR.mul_left _) fun n ↦ ?_
    rw [harg_Xm n, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (centralExpWeight_nonneg j (by positivity))]
    have hψ'_le : ‖(ψ⁻¹ * ηLift⁻¹) n‖ ≤ 1 := by
      by_cases hu : IsUnit (n : ZMod (p ^ m))
      · rw [norm_dirichletChar_of_isUnit (ψ⁻¹ * ηLift⁻¹) hu]
      · rw [MulChar.map_nonunit (ψ⁻¹ * ηLift⁻¹) hu, norm_zero]; exact zero_le_one
    calc ‖twistedFrickeScalar hp hem f.χ ψ‖ *
          (‖(qExpansion 1 g₀).coeff n‖ * ‖(ψ⁻¹ * ηLift⁻¹) n‖ / (n : ℝ) ^ j *
            centralExpWeight j ((n : ℝ) / Xm))
        ≤ ‖twistedFrickeScalar hp hem f.χ ψ‖ *
          (‖(qExpansion 1 g₀).coeff n‖ * 1 / (n : ℝ) ^ j *
            centralExpWeight j ((n : ℝ) / Xm)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hψ'_le (norm_nonneg _)) (by positivity))
              (centralExpWeight_nonneg j (by positivity)))
            (norm_nonneg _)
      _ = _ := by rw [mul_one]
  -- Expand the average using AFE and interchange finite sum with tsum
  have havg_eq : rohrlichCentralPrimitiveAverage p m hk0 f - 1 =
      (((centralExpWeight j (2 * Real.pi * 1 * Y / Real.sqrt L) : ℂ) - 1) +
        ∑' n : ℕ, if n ≤ 1 then (0 : ℂ) else
          ((Pset.card : ℂ)⁻¹ * ∑ ψ ∈ Pset, ψ n) *
            ((qExpansion 1 f.toCuspForm).coeff n / ((n : ℂ) ^ j) *
              (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ))) +
      ∑' n : ℕ, (-1 : ℂ) ^ j * ((qExpansion 1 g₀).coeff n / ((n : ℂ) ^ j) *
          (centralExpWeight j ((n : ℝ) / Xm) : ℂ)) *
        ((Pset.card : ℂ)⁻¹ * ∑ ψ ∈ Pset, twistedFrickeScalar hp hem f.χ ψ * (ψ⁻¹ * ηLift⁻¹) n) := by
    have hafe_sum :
        ∑ ψ ∈ Pset, ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm ((2 * j : ℕ) / 2 : ℂ) =
        (∑' n : ℕ, (∑ ψ ∈ Pset, ψ n) *
            ((qExpansion 1 f.toCuspForm).coeff n / ((n : ℂ) ^ j) *
              (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ))) +
        (∑' n : ℕ, (-1 : ℂ) ^ j * ((qExpansion 1 g₀).coeff n / ((n : ℂ) ^ j) *
            (centralExpWeight j ((n : ℝ) / Xm) : ℂ)) *
          (∑ ψ ∈ Pset, twistedFrickeScalar hp hem f.χ ψ * (ψ⁻¹ * ηLift⁻¹) n)) := by
      have hterm : ∀ ψ ∈ Pset,
          ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm (((2 * j : ℕ) : ℂ) / 2) =
          (∑' n : ℕ, (qExpansion 1 f.toCuspForm).coeff n * ψ n / ((n : ℂ) ^ j) *
            (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ)) +
          (∑' n : ℕ, (-1 : ℂ) ^ j * twistedFrickeScalar hp hem f.χ ψ *
            ((qExpansion 1 g₀).coeff n * (ψ⁻¹ * ηLift⁻¹) n / ((n : ℂ) ^ j) *
              (centralExpWeight j (2 * Real.pi * (n : ℝ) / (Y * Real.sqrt L)) : ℂ))) := by
        intro ψ hψ_mem
        rw [hkj_div, newform_primitiveTwist_central_afe hp hm_ram hk rfl hk0 f ψ
          ((mem_primitiveCharactersPrimePow p m ψ).mp hψ_mem) hY_pos, tsum_mul_left]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        ← Summable.tsum_finsetSum (fun ψ _ ↦ hsum_A ψ),
        ← Summable.tsum_finsetSum (fun ψ _ ↦ hsum_B ψ)]
      congr 1
      · refine tsum_congr fun n ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_; ring
      · refine tsum_congr fun n ↦ ?_
        rw [harg_Xm n, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_; ring
    dsimp only [rohrlichCentralPrimitiveAverage]
    change (Pset.card : ℂ)⁻¹ *
      (∑ ψ ∈ Pset,
        ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm (((2 * j : ℕ) : ℂ) / 2)) - 1 = _
    rw [hafe_sum, mul_add, ← tsum_mul_left, ← tsum_mul_left]
    have hsplit_first :
        (∑' n : ℕ, (Pset.card : ℂ)⁻¹ * ((∑ ψ ∈ Pset, ψ n) *
            ((qExpansion 1 f.toCuspForm).coeff n / ((n : ℂ) ^ j) *
              (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ)))) =
        (centralExpWeight j (2 * Real.pi * 1 * Y / Real.sqrt L) : ℂ) +
        ∑' n : ℕ, if n ≤ 1 then (0 : ℂ) else
          ((Pset.card : ℂ)⁻¹ * ∑ ψ ∈ Pset, ψ n) *
            ((qExpansion 1 f.toCuspForm).coeff n / ((n : ℂ) ^ j) *
              (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ)) := by
      let u : ℕ → ℂ := fun n ↦ (Pset.card : ℂ)⁻¹ * ((∑ ψ ∈ Pset, ψ n) *
        ((qExpansion 1 f.toCuspForm).coeff n / ((n : ℂ) ^ j) *
          (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ)))
      have hu_sum : Summable u := by
        have h1 : Summable fun n : ℕ ↦ ∑ ψ ∈ Pset,
            (qExpansion 1 f.toCuspForm).coeff n * ψ n / ((n : ℂ) ^ j) *
              (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ) :=
          summable_sum fun ψ _ ↦ hsum_A ψ
        refine (h1.mul_left (Pset.card : ℂ)⁻¹).congr fun n ↦ ?_
        dsimp only [u]; rw [Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_; ring
      have hu0 : u 0 = 0 := by
        have ha0 : (qExpansion 1 f.toCuspForm).coeff 0 = 0 :=
          CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
            (TauCeti.one_mem_strictPeriods_Gamma1_map N)
        simp [u, ha0]
      have hu1 : u 1 = (centralExpWeight j (2 * Real.pi * 1 * Y / Real.sqrt L) : ℂ) := by
        dsimp only [u]
        have hsum1 : ∑ ψ ∈ Pset, ψ 1 = (Pset.card : ℂ) := by
          simp
        simp only [f.qExpansion_coeff_one, Nat.cast_one, one_pow, div_one, one_mul, hsum1,
          inv_mul_cancel_left₀ hPset_ne]
      have hdecomp : u = (fun n : ℕ ↦ if n = 1 then u 1 else 0) +
          (fun n : ℕ ↦ if n ≤ 1 then 0 else u n) := by
        funext n
        rcases n with _ | _ | n
        · simp [hu0]
        · simp
        · simp
      have hsum_s1 : Summable (fun n : ℕ ↦ if n = 1 then u 1 else 0) :=
        summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
          rw [Finset.mem_singleton] at hn; simp [hn]
      have hsum_s2 : Summable (fun n : ℕ ↦ if n ≤ 1 then 0 else u n) := by
        have hsub : (fun n : ℕ ↦ if n ≤ 1 then 0 else u n) =
            u - fun n : ℕ ↦ if n = 1 then u 1 else 0 := by
          funext n
          rcases n with _ | _ | n <;> simp [hu0]
        rw [hsub]; exact hu_sum.sub hsum_s1
      change ∑' n : ℕ, u n = _
      conv_lhs => rw [hdecomp]
      simp only [Pi.add_apply]
      rw [hsum_s1.tsum_add hsum_s2, tsum_ite_eq, hu1]
      congr 1
      refine tsum_congr fun n ↦ ?_
      split_ifs <;> [rfl; (dsimp only [u]; ring)]
    rw [hsplit_first]
    have hdual_rew :
        (∑' n : ℕ, (Pset.card : ℂ)⁻¹ *
          ((-1 : ℂ) ^ j * ((qExpansion 1 g₀).coeff n / ((n : ℂ) ^ j) *
            (centralExpWeight j ((n : ℝ) / Xm) : ℂ)) *
          ∑ ψ ∈ Pset, twistedFrickeScalar hp hem f.χ ψ * (ψ⁻¹ * ηLift⁻¹) n)) =
        ∑' n : ℕ, (-1 : ℂ) ^ j * ((qExpansion 1 g₀).coeff n / ((n : ℂ) ^ j) *
          (centralExpWeight j ((n : ℝ) / Xm) : ℂ)) *
          ((Pset.card : ℂ)⁻¹ * ∑ ψ ∈ Pset, twistedFrickeScalar hp hem f.χ ψ * (ψ⁻¹ * ηLift⁻¹) n) :=
      tsum_congr fun n ↦ by ring
    rw [hdual_rew]; ring
  -- Bound 1: Main term ‖W_j(2π Y / √L) - 1‖ ≤ C_main * (p^(-1/32))^m
  have hbd_main : ‖(centralExpWeight j (2 * Real.pi * 1 * Y / Real.sqrt L) : ℂ) - 1‖ ≤
      C_main * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m := by
    rw [show ((1 : ℂ)) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    refine (abs_centralExpWeight_sub_one_le hj (by positivity)).trans ?_
    rw [mul_one, hsqrtL]
    have hp_m_ge : ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m ≥ ((p ^ m : ℕ) : ℝ)⁻¹ := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_neg hp_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
    calc 2 * Real.pi * Y / (Real.sqrt N₀ * ((p ^ m : ℕ) : ℝ))
        ≤ 2 * Real.pi * 1 / (1 * ((p ^ m : ℕ) : ℝ)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hY_le1 Real.two_pi_pos.le)
            (mul_pos zero_lt_one (Nat.cast_pos.mpr (pow_pos hp.pos m)))
            (mul_le_mul_of_nonneg_right hN0_sqrt_ge1 (by positivity))
      _ = C_main * ((p ^ m : ℕ) : ℝ)⁻¹ := by
          dsimp only [C_main]; rw [mul_one, one_mul, div_eq_mul_inv]
      _ ≤ C_main * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m :=
          mul_le_mul_of_nonneg_left hp_m_ge (by positivity)
  -- Bound 2: First-sum tail ≤ C_tail * (p^(-1/32))^m
  have hbd_tail :
      ‖∑' n : ℕ, if n ≤ 1 then (0 : ℂ) else
        ((Pset.card : ℂ)⁻¹ * ∑ ψ ∈ Pset, ψ n) *
          ((qExpansion 1 f.toCuspForm).coeff n / ((n : ℂ) ^ j) *
            (centralExpWeight j (2 * Real.pi * (n : ℝ) * Y / Real.sqrt L) : ℂ))‖ ≤
      C_tail * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m :=
    rohrlich_first_tail_bound hp hm2 f hCf_pos hCf
  -- Bound 3: Dual sum ≤ C_dual * (p^(-1/32))^m
  have hbd_dual :
      ‖∑' n : ℕ, (-1 : ℂ) ^ j * ((qExpansion 1 g₀).coeff n / ((n : ℂ) ^ j) *
          (centralExpWeight j ((n : ℝ) / Xm) : ℂ)) *
        ((Pset.card : ℂ)⁻¹ * ∑ ψ ∈ Pset, twistedFrickeScalar hp hem f.χ ψ * (ψ⁻¹ * ηLift⁻¹) n)‖ ≤
      C_dual * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m :=
    rohrlich_dual_sum_bound hp hm_2e f hsum_gR hbd_gR
  rw [Real.norm_of_nonneg (norm_nonneg _), havg_eq]
  calc ‖((centralExpWeight j (2 * Real.pi * 1 * Y / Real.sqrt L) : ℂ) - 1 + _) + _‖
      ≤ (‖(centralExpWeight j (2 * Real.pi * 1 * Y / Real.sqrt L) : ℂ) - 1‖ + ‖_‖) + ‖_‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C_main * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m +
          C_tail * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m) +
          C_dual * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m :=
        add_le_add (add_le_add hbd_main hbd_tail) hbd_dual
    _ = C_tot * ((p : ℝ) ^ (-(1 / 32 : ℝ))) ^ m := by dsimp only [C_tot]; ring

/-- **Rohrlich's Central-Point Nonvanishing Theorem (Eventual All-Depth Form)**: for every prime
$p$, level $N \ge 1$, even weight $k \ge 2$, and normalized cuspidal newform
$f \in \mathrm{Newform}(N, k)$, there exists $N_0 \ge \max(2, v_p(N) + 1)$ such that for every
depth $m \ge N_0$ there is a primitive Dirichlet character $\psi \bmod p^m$ with
$\|L(f \otimes \psi, k/2)\| \ge 1/2$ and in particular $L(f \otimes \psi, k/2) \ne 0$. -/
theorem exists_primitiveTwist_centralL_ne_zero_eventually {p N k : ℕ} [NeZero N] (hp : p.Prime)
    (hk : 2 ≤ k) (hk_even : Even k) (hk0 : 0 < (k : ℤ)) (f : Newform N (k : ℤ)) :
    ∃ N₀ : ℕ, max 2 (N.factorization p + 1) ≤ N₀ ∧ ∀ m ≥ N₀,
      have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      ∃ ψ : DirichletCharacter ℂ (p ^ m), ψ.IsPrimitive ∧
        (1 / 2 : ℝ) ≤ ‖ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm ((k : ℂ) / 2)‖ ∧
        ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm ((k : ℂ) / 2) ≠ 0 := by
  classical
  have htend := rohrlichCentralPrimitiveAverage_tendsto_one hp hk hk_even hk0 f
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₁, hN₁⟩ := htend (1 / 2) (by norm_num)
  refine ⟨max N₁ (max 2 (N.factorization p + 1)), le_max_right _ _, fun m hm ↦ ?_⟩
  have hm1 : N₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 2 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let Pset := primitiveCharactersPrimePow p m
  have hcard_pos : 0 < Pset.card := by
    rw [card_primitive_dirichletCharacter_primePow hp hm2]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.totient_pos.mpr (pow_pos hp.pos _))
  have hdist := hN₁ m hm1
  rw [dist_eq_norm] at hdist
  have havg_ge : (1 / 2 : ℝ) < ‖rohrlichCentralPrimitiveAverage p m hk0 f‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (rohrlichCentralPrimitiveAverage p m hk0 f)
    rw [norm_one, norm_sub_rev] at htri
    linarith
  by_contra hnone
  have hlt_all : ∀ ψ ∈ Pset,
      ‖ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm ((k : ℂ) / 2)‖ < 1 / 2 := fun ψ hψ ↦
    lt_of_not_ge fun hge ↦ hnone ⟨ψ, (mem_primitiveCharactersPrimePow p m ψ).mp hψ, hge,
      fun h0 ↦ by rw [h0, norm_zero] at hge; linarith⟩
  have hsum_lt : (∑ ψ ∈ Pset, ‖ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm ((k : ℂ) / 2)‖) <
      (Pset.card : ℝ) * (1 / 2 : ℝ) := by
    calc ∑ ψ ∈ Pset, ‖ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm ((k : ℂ) / 2)‖
        < ∑ _ψ ∈ Pset, (1 / 2 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hcard_pos) hlt_all
      _ = (Pset.card : ℝ) * (1 / 2 : ℝ) := by simp
  have havg_lt : ‖rohrlichCentralPrimitiveAverage p m hk0 f‖ < 1 / 2 := by
    dsimp only [rohrlichCentralPrimitiveAverage]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (Pset.card : ℝ)⁻¹ *
          ‖∑ ψ ∈ Pset, ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm ((k : ℂ) / 2)‖
        ≤ (Pset.card : ℝ)⁻¹ *
          ∑ ψ ∈ Pset, ‖ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm ((k : ℂ) / 2)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ < (Pset.card : ℝ)⁻¹ * ((Pset.card : ℝ) * (1 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr (Nat.cast_pos.mpr hcard_pos))
      _ = 1 / 2 := inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hcard_pos.ne') _
  linarith

/-- **Direct $2 j = k$ Central-Twist Nonvanishing Corollary**: for every prime $p$, level
$N \ge 1$, weight $k \ge 2$ with $2 j = k$, and newform $f \in \mathrm{Newform}(N, k)$, there
exists $m \ge \max(2, v_p(N) + 1)$ and a primitive character $\psi \bmod p^m$ with
$L(f \otimes \psi, j) \ne 0$. -/
theorem exists_primitiveTwist_centralL_ne_zero_of_two_mul_eq {p N k j : ℕ} [NeZero N]
    (hp : p.Prime) (hk : 2 ≤ k) (h2j : 2 * j = k) (hk0 : 0 < (k : ℤ)) (f : Newform N (k : ℤ)) :
    ∃ m : ℕ, max 2 (N.factorization p + 1) ≤ m ∧
      have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      ∃ ψ : DirichletCharacter ℂ (p ^ m), ψ.IsPrimitive ∧
        ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm (j : ℂ) ≠ 0 := by
  have hk_even : Even k := ⟨j, by omega⟩
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_primitiveTwist_centralL_ne_zero_eventually hp hk hk_even hk0 f
  obtain ⟨ψ, hψ, -, hne⟩ := hN₀ N₀ le_rfl
  have hj_eq : ((k : ℂ) / 2) = (j : ℂ) := by
    rw [← h2j]; push_cast; ring
  rw [hj_eq] at hne
  exact ⟨N₀, hN₀_ge, ψ, hψ, hne⟩

/-- **Arbitrary-Depth Central-Twist Nonvanishing Corollary**: for any prescribed minimum depth
$m_0 \in \mathbb{N}$, there exists $m \ge \max(m_0, \max(2, v_p(N) + 1))$ and a primitive
$\psi \bmod p^m$ with $L(f \otimes \psi, k/2) \ne 0$. -/
theorem exists_primitiveTwist_centralL_ne_zero_above_depth {p N k : ℕ} [NeZero N] (hp : p.Prime)
    (hk : 2 ≤ k) (hk_even : Even k) (hk0 : 0 < (k : ℤ)) (f : Newform N (k : ℤ)) (m₀ : ℕ) :
    ∃ m : ℕ, max m₀ (max 2 (N.factorization p + 1)) ≤ m ∧
      have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      ∃ ψ : DirichletCharacter ℂ (p ^ m), ψ.IsPrimitive ∧
        ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm ((k : ℂ) / 2) ≠ 0 := by
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_primitiveTwist_centralL_ne_zero_eventually hp hk hk_even hk0 f
  let m := max m₀ N₀
  obtain ⟨ψ, hψ, -, hne⟩ := hN₀ m (le_max_right _ _)
  exact ⟨m, max_le_max_left m₀ hN₀_ge, ψ, hψ, hne⟩

/-- **Simultaneous All-Critical-Integer Nonvanishing Theorem**: for every prime $p$, level
$N \ge 1$, even weight $k \ge 2$, and newform $f \in \mathrm{Newform}(N, k)$, for every
sufficiently large $m$ there exists a primitive character $\psi \bmod p^m$ such that
$L(f \otimes \psi, j) \ne 0$ simultaneously for EVERY critical integer $1 \le j \le k - 1$. -/
theorem exists_primitiveTwist_allCriticalL_ne_zero_eventually {p N k : ℕ} [NeZero N]
    (hp : p.Prime) (hk : 2 ≤ k) (hk_even : Even k) (hk0 : 0 < (k : ℤ)) (f : Newform N (k : ℤ)) :
    ∃ N₀ : ℕ, max 2 (N.factorization p + 1) ≤ N₀ ∧ ∀ m ≥ N₀,
      have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      ∃ ψ : DirichletCharacter ℂ (p ^ m), ψ.IsPrimitive ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
          ModularForm.L hk0 (f.primitiveTwist ψ).toCuspForm (j : ℂ) ≠ 0 := by
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_primitiveTwist_centralL_ne_zero_eventually hp hk hk_even hk0 f
  refine ⟨N₀, hN₀_ge, fun m hm ↦ ?_⟩
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨ψ, hψ, -, hcent⟩ := hN₀ m hm
  refine ⟨ψ, hψ, fun j hj1 hjk ↦ ?_⟩
  by_cases hmid : j = k / 2
  · obtain ⟨r, rfl⟩ := hk_even
    have hjr : j = r := by omega
    have hcast : (j : ℂ) = ((r + r : ℕ) : ℂ) / 2 := by rw [hjr]; push_cast; ring
    rw [hcast]
    exact hcent
  · exact rohrlichOuterCritical_primitiveTwist_ne_zero f ψ hk0 hk_even j hj1 hjk hmid

end MainTheorem

/-! ### 3. Concrete Ground Witness and Root-Number Sharpness -/

section WitnessAndSharpness

/-- **Concrete Ramanujan $\Delta$ Nonvanishing (Central Point $s = 6$)**:
for each prime $p \in \{2, 3, 5, 7\}$, there exists $m \ge 2$ and a primitive character
$\psi \bmod p^m$ such that $L(\Delta \otimes \psi, 6) \ne 0$. -/
theorem rohrlichCentralTwist_discriminant_ne_zero :
    (∃ m ≥ 2, ∃ ψ : DirichletCharacter ℂ (2 ^ m), ψ.IsPrimitive ∧
      ModularForm.L (by norm_num : (0 : ℤ) < 12)
        (rohrlichDiscriminantNewform.primitiveTwist ψ).toCuspForm (6 : ℂ) ≠ 0) ∧
    (∃ m ≥ 2, ∃ ψ : DirichletCharacter ℂ (3 ^ m), ψ.IsPrimitive ∧
      ModularForm.L (by norm_num : (0 : ℤ) < 12)
        (rohrlichDiscriminantNewform.primitiveTwist ψ).toCuspForm (6 : ℂ) ≠ 0) ∧
    (∃ m ≥ 2, ∃ ψ : DirichletCharacter ℂ (5 ^ m), ψ.IsPrimitive ∧
      ModularForm.L (by norm_num : (0 : ℤ) < 12)
        (rohrlichDiscriminantNewform.primitiveTwist ψ).toCuspForm (6 : ℂ) ≠ 0) ∧
    (∃ m ≥ 2, ∃ ψ : DirichletCharacter ℂ (7 ^ m), ψ.IsPrimitive ∧
      ModularForm.L (by norm_num : (0 : ℤ) < 12)
        (rohrlichDiscriminantNewform.primitiveTwist ψ).toCuspForm (6 : ℂ) ≠ 0) := by
  have hk0 : (0 : ℤ) < ((12 : ℕ) : ℤ) := by norm_num
  have hinst : ∀ {p : ℕ} [NeZero p], p.Prime →
      ∃ m ≥ 2, ∃ ψ : DirichletCharacter ℂ (p ^ m), ψ.IsPrimitive ∧
        ModularForm.L hk0
          (rohrlichDiscriminantNewform.primitiveTwist ψ).toCuspForm (6 : ℂ) ≠ 0 := by
    intro p _ hp
    obtain ⟨m, hm, ψ, hψ, hne⟩ := exists_primitiveTwist_centralL_ne_zero_of_two_mul_eq (j := 6) hp
      (by norm_num : 2 ≤ 12) (by norm_num) hk0 rohrlichDiscriminantNewform
    exact ⟨m, le_trans (le_max_left _ _) hm, ψ, hψ, hne⟩
  exact ⟨hinst Nat.prime_two, hinst Nat.prime_three, hinst Nat.prime_five, hinst Nat.prime_seven⟩

/-- **Sharpness Witness (Forced Central Vanishing Under Root Number $-1$)**: if a cusp form $F$
of level $L$ and even weight $k = 2 j \ge 2$ satisfies $\mathcal{W}_L F = \varepsilon F$ with
functional-equation sign $(-1)^j \varepsilon = -1$, then its central value $L(F, k/2)$ vanishes
identically, demonstrating that Rohrlich's theorem necessarily requires selecting $\psi$ rather
than holding for an arbitrary individual twist. -/
theorem rohrlichCentralTwist_sharpness_oddSign_vanishes {L k j : ℕ} [NeZero L]
    (hkj : k = 2 * j) (hk0 : 0 < (k : ℤ)) (F : CuspForm ((Gamma1 L).map (mapGL ℝ)) (k : ℤ))
    {ε : ℂ} (hε : TauCeti.normalizedFrickeOperatorCusp (k : ℤ) F = ε • F)
    (hsign : (-1 : ℂ) ^ j * ε = -1) :
    ModularForm.L hk0 F (((k : ℤ) : ℂ) / 2) = 0 := by
  have hI : Complex.I ^ (k : ℤ) * ε ≠ 1 := by
    rw [hkj, Nat.cast_mul, Nat.cast_ofNat, zpow_mul, zpow_ofNat, Complex.I_sq, zpow_natCast,
      hsign]
    norm_num
  exact CuspForm.L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul F hk0 hε hI

end WitnessAndSharpness

end PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly
