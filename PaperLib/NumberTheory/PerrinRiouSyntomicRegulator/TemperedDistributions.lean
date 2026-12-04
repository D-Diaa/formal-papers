/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.AmiceIwasawaAlgebra
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Product
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Transform
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Basic

/-!
# Tempered $p$-Adic Distributions and the Amice–Vélu / Colmez Growth-Order Equivalence

This module develops tempered locally analytic $p$-adic distributions
$\mathcal{D}_h(\mathbb{Z}_p, K)$ of growth order $h \in \mathbb{R}$ on the canonical carrier
`TauCeti.LocallyAnalyticDistribution p K`:

* `SyntomicRegulator.temperedDistSubmodule`: the $K$-submodule of locally analytic distributions
  satisfying stage-seminorm growth $\|\mu\|_m \le C (p^m)^h$, monotone in $h$.
* `SyntomicRegulator.mem_temperedDistSubmodule_iff_hasLogGrowthOrder` and
  `SyntomicRegulator.temperedDistAmiceEquiv`: the genuine Amice–Vélu / Colmez equivalence
  identifying $\mathcal{D}_h(\mathbb{Z}_p, K)$ with logarithmic growth-order analytic series
  $\mathcal{H}_h(K)$ for every $h \ge 0$ via `gaussNorm_amiceRadius_le_stageSeminorm` and
  `stageSeminorm_le_mul_gaussNorm_amiceRadius_succ`.
* `SyntomicRegulator.distConv`, `SyntomicRegulator.stageSeminorm_distConv_le`, and
  `SyntomicRegulator.temperedDistConv`: bilinear convolution on locally analytic distributions,
  stage-seminorm submultiplicativity $\|\mu * \nu\|_m \le \|\mu\|_m \|\nu\|_m$, and the graded
  convolution pairing $\mathcal{D}_{h_1} \times \mathcal{D}_{h_2} \to \mathcal{D}_{h_1 + h_2}$.
* `SyntomicRegulator.ofMeasureTempered`, `SyntomicRegulator.ofPadicMeasureTempered`, and
  `SyntomicRegulator.ofPadicUnitsMeasureTempered`: canonical injective embeddings of
  $D(\mathbb{Z}_p, K)$, $D(\mathbb{Z}_p, \mathbb{Z}_p)$, and $D(\mathbb{Z}_p^\times, \mathbb{Z}_p)$
  into $\mathcal{D}_0(\mathbb{Z}_p, K)$, together with the sharpness witness
  `exists_temperedDist_order_one_not_order_zero` realizing $\log(1 + X) \in \mathcal{D}_1 \setminus
  \mathcal{D}_0$ outside the range of continuous measures.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Y. Amice and J. Vélu (1975), *Distributions $p$-adiques associées aux séries de Hecke*,
  Astérisque 24–25, 119–131.
* B. Perrin-Riou (1994), *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*,
  Invent. Math. 115, 81–161.
* P. Colmez (1998), *Théorie d'Iwasawa des représentations de de Rham d'un corps local*,
  Ann. of Math. (2) 148, 485–571.
-/

public section

noncomputable section

open scoped PowerSeries
open AbstractMeasure PowerSeries

namespace SyntomicRegulator

section TemperedDistributions

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- The $K$-submodule $\mathcal{D}_h(\mathbb{Z}_p, K) \subseteq \mathcal{D}(\mathbb{Z}_p, K)$
of tempered locally analytic distributions of growth order $h \in \mathbb{R}$, defined canonically
on `TauCeti.LocallyAnalyticDistribution p K` by stage-seminorm growth
$\|\mu\|_m \le C (p^m)^h$. -/
def temperedDistSubmodule (h : ℝ) : Submodule K (TauCeti.LocallyAnalyticDistribution p K) where
  carrier := {μ | ∃ C : ℝ, 0 ≤ C ∧
    ∀ m : ℕ, TauCeti.LocallyAnalyticDistribution.stageSeminorm m μ ≤ C * ((p : ℝ) ^ m) ^ h}
  zero_mem' := ⟨0, le_rfl, fun m ↦ by simp⟩
  add_mem' := by
    rintro μ ν ⟨C₁, hC₁, hμ⟩ ⟨C₂, hC₂, hν⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun m ↦ ?_⟩
    rw [add_mul]
    exact (map_add_le_add (TauCeti.LocallyAnalyticDistribution.stageSeminorm m) μ ν).trans
      (add_le_add (hμ m) (hν m))
  smul_mem' := by
    rintro c μ ⟨C, hC, hμ⟩
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun m ↦ ?_⟩
    rw [map_smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hμ m) (norm_nonneg c)

@[simp]
theorem mem_temperedDistSubmodule_iff {h : ℝ} {μ : TauCeti.LocallyAnalyticDistribution p K} :
    μ ∈ temperedDistSubmodule p K h ↔
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ m : ℕ, TauCeti.LocallyAnalyticDistribution.stageSeminorm m μ ≤ C * ((p : ℝ) ^ m) ^ h :=
  Iff.rfl

theorem temperedDistSubmodule_mono {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) :
    temperedDistSubmodule p K h₁ ≤ temperedDistSubmodule p K h₂ := by
  rintro μ ⟨C, hC, hμ⟩
  refine ⟨C, hC, fun m ↦ (hμ m).trans ?_⟩
  have hpm : (1 : ℝ) ≤ (p : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hp.out.one_le)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hpm hle) hC

private theorem amiceRadius_natLog_pow_ge (n : ℕ) :
    ((p : ℝ) ^ (2 : ℕ))⁻¹ ≤ TauCeti.amiceRadius p (Nat.log p n) ^ n := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hpos_den : 0 < ((p : ℝ) - 1) * (p : ℝ) ^ (Nat.log p n) := by positivity
  have hlt : (n : ℝ) < (p : ℝ) ^ (Nat.log p n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self hp.out.one_lt n
  have hle : (n : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (Nat.log p n)) ≤ 2 := by
    rw [div_le_iff₀ hpos_den]
    have hpow : (p : ℝ) ^ (Nat.log p n + 1) = (p : ℝ) * (p : ℝ) ^ (Nat.log p n) := by
      rw [pow_succ']
    have hpm_nn : (0 : ℝ) ≤ (p : ℝ) ^ (Nat.log p n) := by positivity
    nlinarith
  rw [TauCeti.amiceRadius_pow]
  calc
    ((p : ℝ) ^ (2 : ℕ))⁻¹ = (p : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two]
    _ ≤ (p : ℝ) ^ (-((n : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (Nat.log p n)))) :=
      Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg hle)

private theorem rpow_mul_amiceRadius_succ_pow_le {h : ℝ} (hh : 0 ≤ h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m n : ℕ,
      ((n : ℝ) + 1) ^ h * TauCeti.amiceRadius p (m + 1) ^ n ≤ B * ((p : ℝ) ^ m) ^ h := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  let k : ℕ := Nat.ceil h
  have hk : h ≤ (k : ℝ) := Nat.le_ceil h
  let cp : ℝ := Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
  have hcp_pos : 0 < cp := by positivity
  let B : ℝ := max ((2 : ℝ) ^ h) ((2 / cp) ^ h * (k.factorial : ℝ))
  refine ⟨B, le_trans (by positivity) (le_max_left _ _), fun m n ↦ ?_⟩
  have hpm_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ m := one_le_pow₀ hp1.le
  by_cases hnm : n ≤ p ^ m
  · have hn1 : (n : ℝ) + 1 ≤ 2 * (p : ℝ) ^ m := by
      have hnm' : (n : ℝ) ≤ (p : ℝ) ^ m := by exact_mod_cast hnm
      linarith
    have hr_le1 : TauCeti.amiceRadius p (m + 1) ^ n ≤ 1 :=
      pow_le_one₀ (TauCeti.amiceRadius_pos (p := p) (m + 1)).le
        (TauCeti.amiceRadius_lt_one (p := p) (m + 1)).le
    calc
      ((n : ℝ) + 1) ^ h * TauCeti.amiceRadius p (m + 1) ^ n
          ≤ ((n : ℝ) + 1) ^ h * 1 :=
        mul_le_mul_of_nonneg_left hr_le1 (by positivity)
      _ = ((n : ℝ) + 1) ^ h := mul_one _
      _ ≤ (2 * (p : ℝ) ^ m) ^ h := Real.rpow_le_rpow (by positivity) hn1 hh
      _ = (2 : ℝ) ^ h * ((p : ℝ) ^ m) ^ h := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ B * ((p : ℝ) ^ m) ^ h :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hn_gt : p ^ m < n := lt_of_not_ge hnm
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := lt_of_le_of_lt (Nat.one_le_pow m p hp.out.pos) hn_gt |>.le
      exact_mod_cast this
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    let u : ℝ := (n : ℝ) * Real.log (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (m + 1))
    have hu_nn : 0 ≤ u := by positivity
    have hrad : TauCeti.amiceRadius p (m + 1) ^ n = Real.exp (-u) := by
      rw [TauCeti.amiceRadius_pow, Real.rpow_def_of_pos hp_pos]
      congr 1; simp only [u]; ring
    have h2n : 2 * (n : ℝ) = (2 / cp) * (p : ℝ) ^ m * u := by
      simp only [cp, u, pow_succ]
      have hpm_ne : (p : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hpm_ne, hp_pos.ne', hp_sub_pos.ne', hlogp_pos.ne']
    have hu_bound : u ^ h * Real.exp (-u) ≤ (k.factorial : ℝ) := by
      by_cases hu1 : u ≤ 1
      · have huh : u ^ h ≤ 1 := Real.rpow_le_one hu_nn hu1 hh
        have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        calc
          u ^ h * Real.exp (-u) ≤ 1 * 1 :=
            mul_le_mul huh hexp (Real.exp_pos _).le zero_le_one
          _ = 1 := mul_one _
          _ ≤ (k.factorial : ℝ) := hfac
      · have hu1' : 1 ≤ u := le_of_not_ge hu1
        have huh : u ^ h ≤ u ^ k := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hu1' hk
        have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hpow_le : u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
          have := Real.pow_div_factorial_le_exp u hu_nn k
          rwa [div_le_iff₀ hfac_pos, mul_comm] at this
        calc
          u ^ h * Real.exp (-u) ≤ ((k.factorial : ℝ) * Real.exp u) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right (huh.trans hpow_le) (Real.exp_pos _).le
          _ = (k.factorial : ℝ) * (Real.exp u * Real.exp (-u)) := by ring
          _ = (k.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc
      ((n : ℝ) + 1) ^ h * TauCeti.amiceRadius p (m + 1) ^ n
          ≤ (2 * (n : ℝ)) ^ h * Real.exp (-u) := by
        rw [hrad]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) hn1 hh) (Real.exp_pos _).le
      _ = ((2 / cp) ^ h * ((p : ℝ) ^ m) ^ h * u ^ h) * Real.exp (-u) := by
        rw [h2n, Real.mul_rpow (by positivity) hu_nn,
          Real.mul_rpow (by positivity) (by positivity)]
      _ = (2 / cp) ^ h * (u ^ h * Real.exp (-u)) * ((p : ℝ) ^ m) ^ h := by ring
      _ ≤ (2 / cp) ^ h * (k.factorial : ℝ) * ((p : ℝ) ^ m) ^ h := by
        gcongr
      _ ≤ B * ((p : ℝ) ^ m) ^ h :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

section AmiceVelu

variable [NormedAlgebra ℚ_[p] K]

/-- **Amice–Vélu / Colmez growth-order equivalence**: for $h \ge 0$, a locally analytic
distribution $\mu \in \mathcal{D}(\mathbb{Z}_p, K)$ lies in $\mathcal{D}_h(\mathbb{Z}_p, K)$
(i.e. $\|\mu\|_m \le C (p^m)^h$) if and only if its Amice transform
$\mathcal{A}(\mu) \in K\llbracket X \rrbracket$ has logarithmic growth order $h$. -/
theorem mem_temperedDistSubmodule_iff_hasLogGrowthOrder {h : ℝ} (hh : 0 ≤ h)
    (μ : TauCeti.LocallyAnalyticDistribution p K) :
    μ ∈ temperedDistSubmodule p K h ↔
      HasLogGrowthOrder K h (TauCeti.LocallyAnalyticDistribution.amiceTransform μ) := by
  rw [hasLogGrowthOrder_iff]
  constructor
  · rintro ⟨C, hC, hμ⟩
    refine ⟨C * (p : ℝ) ^ (2 : ℕ), by positivity, fun n ↦ ?_⟩
    have hopen := TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ
    by_cases hn0 : n = 0
    · subst hn0
      have hgn : (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).HasGaussNorm norm
          (TauCeti.amiceRadius p 0) :=
        (TauCeti.onOpenDisc_iff_forall_hasGaussNorm_amiceRadius (p := p)).mp hopen 0
      have h0 : ‖(TauCeti.LocallyAnalyticDistribution.amiceTransform μ).coeff 0‖ ≤ C := by
        have hle := PowerSeries.le_gaussNorm norm (TauCeti.amiceRadius p 0)
          (TauCeti.LocallyAnalyticDistribution.amiceTransform μ) hgn 0
        rw [pow_zero, mul_one] at hle
        exact hle.trans ((TauCeti.LocallyAnalyticDistribution.gaussNorm_amiceRadius_le_stageSeminorm
          μ 0).trans (by simpa using hμ 0))
      have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) :=
        one_le_pow₀ (by exact_mod_cast hp.out.one_le)
      have hcp : C ≤ C * (p : ℝ) ^ (2 : ℕ) := le_mul_of_one_le_right hC hp2
      simpa using h0.trans hcp
    · set m : ℕ := Nat.log p n
      have hgn : (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).HasGaussNorm norm
          (TauCeti.amiceRadius p m) :=
        (TauCeti.onOpenDisc_iff_forall_hasGaussNorm_amiceRadius (p := p)).mp hopen m
      have hle1 : ‖(TauCeti.LocallyAnalyticDistribution.amiceTransform μ).coeff n‖ *
          TauCeti.amiceRadius p m ^ n ≤ C * ((p : ℝ) ^ m) ^ h :=
        (PowerSeries.le_gaussNorm norm (TauCeti.amiceRadius p m)
          (TauCeti.LocallyAnalyticDistribution.amiceTransform μ) hgn n).trans
          ((TauCeti.LocallyAnalyticDistribution.gaussNorm_amiceRadius_le_stageSeminorm μ m).trans
            (hμ m))
      have hrad : ((p : ℝ) ^ (2 : ℕ))⁻¹ ≤ TauCeti.amiceRadius p m ^ n :=
        amiceRadius_natLog_pow_ge p n
      have hmul : ‖(TauCeti.LocallyAnalyticDistribution.amiceTransform μ).coeff n‖ *
          ((p : ℝ) ^ (2 : ℕ))⁻¹ ≤ C * ((p : ℝ) ^ m) ^ h :=
        (mul_le_mul_of_nonneg_left hrad (norm_nonneg _)).trans hle1
      have hp2_pos : (0 : ℝ) < (p : ℝ) ^ (2 : ℕ) := by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
        positivity
      have hcoeff_le : ‖(TauCeti.LocallyAnalyticDistribution.amiceTransform μ).coeff n‖ ≤
          C * (p : ℝ) ^ (2 : ℕ) * ((p : ℝ) ^ m) ^ h := by
        have h := mul_le_mul_of_nonneg_right hmul hp2_pos.le
        have hL : ‖(TauCeti.LocallyAnalyticDistribution.amiceTransform μ).coeff n‖ *
            ((p : ℝ) ^ (2 : ℕ))⁻¹ * (p : ℝ) ^ (2 : ℕ) =
            ‖(TauCeti.LocallyAnalyticDistribution.amiceTransform μ).coeff n‖ := by
          rw [mul_assoc, inv_mul_cancel₀ hp2_pos.ne', mul_one]
        rw [hL] at h
        linarith
      have hpm_le : (p : ℝ) ^ m ≤ (n : ℝ) + 1 := by
        have hlog : p ^ m ≤ n := Nat.pow_log_le_self p hn0
        have hlog' : (p : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast hlog
        linarith
      exact hcoeff_le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hpm_le hh) (by positivity))
  · rintro ⟨C, hC, hF⟩
    rcases rpow_mul_amiceRadius_succ_pow_le p hh with ⟨B, hB, hB_le⟩
    refine ⟨(p : ℝ) * (C * B), by positivity, fun m ↦ ?_⟩
    have hstep :=
      TauCeti.LocallyAnalyticDistribution.stageSeminorm_le_mul_gaussNorm_amiceRadius_succ μ m
    have hgn_le : (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
        (TauCeti.amiceRadius p (m + 1)) ≤ C * B * ((p : ℝ) ^ m) ^ h := by
      rw [PowerSeries.gaussNorm_eq]
      refine ciSup_le fun n ↦ ?_
      have hr_nn : 0 ≤ TauCeti.amiceRadius p (m + 1) ^ n :=
        pow_nonneg (TauCeti.amiceRadius_pos (p := p) (m + 1)).le n
      calc
        ‖(TauCeti.LocallyAnalyticDistribution.amiceTransform μ).coeff n‖ *
            TauCeti.amiceRadius p (m + 1) ^ n
            ≤ C * ((n : ℝ) + 1) ^ h * TauCeti.amiceRadius p (m + 1) ^ n :=
          mul_le_mul_of_nonneg_right (hF n) hr_nn
        _ = C * (((n : ℝ) + 1) ^ h * TauCeti.amiceRadius p (m + 1) ^ n) := by ring
        _ ≤ C * (B * ((p : ℝ) ^ m) ^ h) := mul_le_mul_of_nonneg_left (hB_le m n) hC
        _ = C * B * ((p : ℝ) ^ m) ^ h := by ring
    calc
      TauCeti.LocallyAnalyticDistribution.stageSeminorm m μ
          ≤ (p : ℝ) * (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).gaussNorm norm
            (TauCeti.amiceRadius p (m + 1)) := hstep
      _ ≤ (p : ℝ) * (C * B * ((p : ℝ) ^ m) ^ h) :=
        mul_le_mul_of_nonneg_left hgn_le (by exact_mod_cast hp.out.pos.le)
      _ = (p : ℝ) * (C * B) * ((p : ℝ) ^ m) ^ h := by ring

/-- The canonical Amice $K$-linear isomorphism
$\mathcal{D}_h(\mathbb{Z}_p, K) \xrightarrow{\;\sim\;} \mathcal{H}_h(K)$ for $h \ge 0$,
restricting `TauCeti.LocallyAnalyticDistribution.amiceTransform`. -/
def temperedDistAmiceEquiv {h : ℝ} (hh : 0 ≤ h) :
    temperedDistSubmodule p K h ≃ₗ[K] logGrowthSubmodule K h where
  toFun μ :=
    ⟨⟨TauCeti.LocallyAnalyticDistribution.amiceTransform μ.1,
      PowerSeries.OnOpenDisc.mem_subring.mpr
        (TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ.1)⟩,
      mem_logGrowthSubmodule_iff.mpr
        ((mem_temperedDistSubmodule_iff_hasLogGrowthOrder p K hh μ.1).mp μ.2)⟩
  invFun f :=
    ⟨TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc p
      (PowerSeries.OnOpenDisc.mem_subring.mp f.1.2),
      (mem_temperedDistSubmodule_iff_hasLogGrowthOrder p K hh _).mpr (by
        rw [TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc]
        exact mem_logGrowthSubmodule_iff.mp f.2)⟩
  map_add' μ ν := by
    apply Subtype.ext; apply Subtype.ext
    exact map_add TauCeti.LocallyAnalyticDistribution.amiceTransform μ.1 ν.1
  map_smul' c μ := by
    apply Subtype.ext; apply Subtype.ext
    exact map_smul TauCeti.LocallyAnalyticDistribution.amiceTransform c μ.1
  left_inv μ := by
    apply Subtype.ext
    exact TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc_amiceTransform μ.1
  right_inv f := by
    apply Subtype.ext; apply Subtype.ext
    exact TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc p
      (PowerSeries.OnOpenDisc.mem_subring.mp f.1.2)

@[simp]
theorem coe_temperedDistAmiceEquiv {h : ℝ} (hh : 0 ≤ h) (μ : temperedDistSubmodule p K h) :
    ((temperedDistAmiceEquiv p K hh μ : PowerSeries.OnOpenDisc.subring K 1) : K⟦X⟧) =
      TauCeti.LocallyAnalyticDistribution.amiceTransform μ.1 := by rfl

@[simp]
theorem amiceTransform_temperedDistAmiceEquiv_symm {h : ℝ} (hh : 0 ≤ h)
    (f : logGrowthSubmodule K h) :
    TauCeti.LocallyAnalyticDistribution.amiceTransform
        ((temperedDistAmiceEquiv p K hh).symm f).1 = (f.1 : K⟦X⟧) :=
  TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc p
    (PowerSeries.OnOpenDisc.mem_subring.mp f.1.2)

/-- Bilinear convolution product on `TauCeti.LocallyAnalyticDistribution p K`, uniquely determined
by multiplying Amice transforms on the open unit disc. -/
def distConv :
    TauCeti.LocallyAnalyticDistribution p K →ₗ[K]
      TauCeti.LocallyAnalyticDistribution p K →ₗ[K]
        TauCeti.LocallyAnalyticDistribution p K :=
  LinearMap.mk₂ K
    (fun μ ν ↦ TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc p
      ((TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ).mul
        (TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform ν)))
    (fun μ₁ μ₂ ν ↦ TauCeti.LocallyAnalyticDistribution.amiceTransform_injective (by
      simp [TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc, add_mul]))
    (fun c μ ν ↦ TauCeti.LocallyAnalyticDistribution.amiceTransform_injective (by
      simp [TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc,
        Algebra.smul_mul_assoc]))
    (fun μ ν₁ ν₂ ↦ TauCeti.LocallyAnalyticDistribution.amiceTransform_injective (by
      simp [TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc, mul_add]))
    (fun c μ ν ↦ TauCeti.LocallyAnalyticDistribution.amiceTransform_injective (by
      simp [TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc,
        Algebra.mul_smul_comm]))

@[simp]
theorem amiceTransform_distConv (μ ν : TauCeti.LocallyAnalyticDistribution p K) :
    TauCeti.LocallyAnalyticDistribution.amiceTransform (distConv p K μ ν) =
      TauCeti.LocallyAnalyticDistribution.amiceTransform μ *
        TauCeti.LocallyAnalyticDistribution.amiceTransform ν :=
  TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc p _

/-- Stage-seminorm submultiplicativity of convolution on `TauCeti.LocallyAnalyticDistribution`:
$\|\mu * \nu\|_m \le \|\mu\|_m \cdot \|\nu\|_m$ at every stage $m \in \mathbb{N}$. -/
theorem stageSeminorm_distConv_le (m : ℕ) (μ ν : TauCeti.LocallyAnalyticDistribution p K) :
    TauCeti.LocallyAnalyticDistribution.stageSeminorm m (distConv p K μ ν) ≤
      TauCeti.LocallyAnalyticDistribution.stageSeminorm m μ *
        TauCeti.LocallyAnalyticDistribution.stageSeminorm m ν := by
  rw [TauCeti.LocallyAnalyticDistribution.stageSeminorm_eq_amiceDualNorm,
    TauCeti.LocallyAnalyticDistribution.stageSeminorm_eq_amiceDualNorm,
    TauCeti.LocallyAnalyticDistribution.stageSeminorm_eq_amiceDualNorm,
    amiceTransform_distConv]
  refine TauCeti.amiceDualNorm_mul_le ?_ ?_
  · exact (TauCeti.onOpenDisc_iff_forall_bddAbove_norm_coeff_mul_norm_factorial (p := p)).mp
      (TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ) m
  · exact (TauCeti.onOpenDisc_iff_forall_bddAbove_norm_coeff_mul_norm_factorial (p := p)).mp
      (TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform ν) m

/-- Convolution adds tempered growth orders: $\mathcal{D}_{h_1} * \mathcal{D}_{h_2} \subseteq
\mathcal{D}_{h_1 + h_2}$ for all $h_1, h_2 \in \mathbb{R}$. -/
theorem distConv_mem_temperedDistSubmodule {h₁ h₂ : ℝ}
    {μ ν : TauCeti.LocallyAnalyticDistribution p K}
    (hμ : μ ∈ temperedDistSubmodule p K h₁) (hν : ν ∈ temperedDistSubmodule p K h₂) :
    distConv p K μ ν ∈ temperedDistSubmodule p K (h₁ + h₂) := by
  rcases hμ with ⟨C₁, hC₁, hμ⟩
  rcases hν with ⟨C₂, hC₂, hν⟩
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun m ↦ ?_⟩
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    positivity
  calc
    TauCeti.LocallyAnalyticDistribution.stageSeminorm m (distConv p K μ ν)
        ≤ TauCeti.LocallyAnalyticDistribution.stageSeminorm m μ *
          TauCeti.LocallyAnalyticDistribution.stageSeminorm m ν :=
      stageSeminorm_distConv_le p K m μ ν
    _ ≤ (C₁ * ((p : ℝ) ^ m) ^ h₁) * (C₂ * ((p : ℝ) ^ m) ^ h₂) :=
      mul_le_mul (hμ m) (hν m) (apply_nonneg _ _) (by positivity)
    _ = (C₁ * C₂) * (((p : ℝ) ^ m) ^ h₁ * ((p : ℝ) ^ m) ^ h₂) := by ring
    _ = (C₁ * C₂) * ((p : ℝ) ^ m) ^ (h₁ + h₂) := by rw [← Real.rpow_add hpm_pos]

/-- Bilinear convolution $\mathcal{D}_{h_1}(\mathbb{Z}_p, K) \times
\mathcal{D}_{h_2}(\mathbb{Z}_p, K) \to \mathcal{D}_{h_1 + h_2}(\mathbb{Z}_p, K)$. -/
def temperedDistConv (h₁ h₂ : ℝ) :
    temperedDistSubmodule p K h₁ →ₗ[K] temperedDistSubmodule p K h₂ →ₗ[K]
      temperedDistSubmodule p K (h₁ + h₂) :=
  LinearMap.mk₂ K
    (fun μ ν ↦ ⟨distConv p K μ.1 ν.1, distConv_mem_temperedDistSubmodule p K μ.2 ν.2⟩)
    (fun μ₁ μ₂ ν ↦ Subtype.ext (by simp))
    (fun c μ ν ↦ Subtype.ext (by simp))
    (fun μ ν₁ ν₂ ↦ Subtype.ext (by simp))
    (fun c μ ν ↦ Subtype.ext (by simp))

@[simp]
theorem coe_temperedDistConv {h₁ h₂ : ℝ} (μ : temperedDistSubmodule p K h₁)
    (ν : temperedDistSubmodule p K h₂) :
    (temperedDistConv p K h₁ h₂ μ ν : TauCeti.LocallyAnalyticDistribution p K) =
      distConv p K μ.1 ν.1 := by
  simp [temperedDistConv]

end AmiceVelu

section MeasureBridge

/-- Every continuous measure $\mu \in D(\mathbb{Z}_p, K)$ embeds into bounded tempered
distributions $\mathcal{D}_0(\mathbb{Z}_p, K)$ via `LocallyAnalyticDistribution.ofMeasure`. -/
theorem ofMeasure_mem_temperedDistSubmodule_zero (μ : AbstractMeasure ℤ_[p] K K) :
    TauCeti.LocallyAnalyticDistribution.ofMeasure μ ∈ temperedDistSubmodule p K 0 :=
  ⟨‖AbstractMeasure.toCLMEquiv μ‖, norm_nonneg _, fun m ↦ by
    rw [Real.rpow_zero, mul_one]
    exact TauCeti.LocallyAnalyticDistribution.stageSeminorm_ofMeasure_le μ m⟩

/-- Canonical injective $K$-linear embedding $D(\mathbb{Z}_p, K) \hookrightarrow
\mathcal{D}_0(\mathbb{Z}_p, K)$. -/
def ofMeasureTempered : AbstractMeasure ℤ_[p] K K →ₗ[K] temperedDistSubmodule p K 0 where
  toFun μ := ⟨TauCeti.LocallyAnalyticDistribution.ofMeasure μ,
    ofMeasure_mem_temperedDistSubmodule_zero p K μ⟩
  map_add' _ _ := Subtype.ext (map_add TauCeti.LocallyAnalyticDistribution.ofMeasure _ _)
  map_smul' _ _ := Subtype.ext (map_smul TauCeti.LocallyAnalyticDistribution.ofMeasure _ _)

@[simp]
theorem coe_ofMeasureTempered (μ : AbstractMeasure ℤ_[p] K K) :
    (ofMeasureTempered p K μ : TauCeti.LocallyAnalyticDistribution p K) =
      TauCeti.LocallyAnalyticDistribution.ofMeasure μ := by rfl

theorem ofMeasureTempered_injective : Function.Injective (ofMeasureTempered p K) :=
  fun _ _ h ↦ TauCeti.LocallyAnalyticDistribution.ofMeasure_injective (congrArg Subtype.val h)

end MeasureBridge

section PadicMeasureBridge

private theorem norm_algebraMap_padicInt_le_one (a : ℤ_[p]) :
    ‖(algebraMap ℤ_[p] ℚ_[p]) a‖ ≤ 1 := by
  exact PadicInt.norm_le_one a

/-- Canonical additive embedding $D(\mathbb{Z}_p, \mathbb{Z}_p) \hookrightarrow
\mathcal{D}_0(\mathbb{Z}_p, \mathbb{Q}_p)$ obtained by extending coefficients from
$\mathbb{Z}_p$ to $\mathbb{Q}_p$ and applying `LocallyAnalyticDistribution.ofMeasure`. -/
def ofPadicMeasureTempered : D(ℤ_[p], ℤ_[p]) →+ temperedDistSubmodule p ℚ_[p] 0 :=
  (ofMeasureTempered p ℚ_[p]).toAddMonoidHom.comp
    (AbstractMeasure.extendCoefficients (algebraMap ℤ_[p] ℚ_[p])
      (norm_algebraMap_padicInt_le_one p))

theorem ofPadicMeasureTempered_smul (c : ℤ_[p]) (μ : D(ℤ_[p], ℤ_[p])) :
    ofPadicMeasureTempered p (c • μ) = (c : ℚ_[p]) • ofPadicMeasureTempered p μ := by
  apply Subtype.ext
  change TauCeti.LocallyAnalyticDistribution.ofMeasure
      (AbstractMeasure.extendCoefficients (algebraMap ℤ_[p] ℚ_[p])
        (norm_algebraMap_padicInt_le_one p) (c • μ)) =
    (c : ℚ_[p]) • TauCeti.LocallyAnalyticDistribution.ofMeasure
      (AbstractMeasure.extendCoefficients (algebraMap ℤ_[p] ℚ_[p])
        (norm_algebraMap_padicInt_le_one p) μ)
  rw [AbstractMeasure.extendCoefficients_smul, map_smul]; rfl

theorem amiceTransform_ofPadicMeasureTempered (μ : D(ℤ_[p], ℤ_[p])) :
    TauCeti.LocallyAnalyticDistribution.amiceTransform (ofPadicMeasureTempered p μ).1 =
      PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) μ.amiceTransform := by
  change TauCeti.LocallyAnalyticDistribution.amiceTransform
      (TauCeti.LocallyAnalyticDistribution.ofMeasure
        (AbstractMeasure.extendCoefficients (algebraMap ℤ_[p] ℚ_[p])
          (norm_algebraMap_padicInt_le_one p) μ)) = _
  rw [TauCeti.LocallyAnalyticDistribution.amiceTransform_ofMeasure]
  ext n
  rw [AbstractMeasure.coeff_amiceTransform, PowerSeries.coeff_map,
    AbstractMeasure.coeff_amiceTransform]
  have hcont : Continuous (algebraMap ℤ_[p] ℚ_[p]) := continuous_subtype_val
  have hcomp : ((⟨algebraMap ℤ_[p] ℚ_[p], hcont⟩ : C(ℤ_[p], ℚ_[p])).comp
      (PadicInt.mahlerTerm (p := p) (1 : ℤ_[p]) n)) =
      PadicInt.mahlerTerm (p := p) (1 : ℚ_[p]) n := by
    ext x
    change ((PadicInt.mahlerTerm (p := p) (1 : ℤ_[p]) n x : ℤ_[p]) : ℚ_[p]) =
      PadicInt.mahlerTerm (p := p) (1 : ℚ_[p]) n x
    simp [PadicInt.mahlerTerm, Algebra.smul_def]
  have happ := AbstractMeasure.extendCoefficients_apply_comp (algebraMap ℤ_[p] ℚ_[p])
    (norm_algebraMap_padicInt_le_one p) (μ := μ) hcont
    (PadicInt.mahlerTerm (p := p) (1 : ℤ_[p]) n)
  rw [hcomp] at happ
  simpa [PadicInt.mahlerTerm] using happ

theorem ofPadicMeasureTempered_injective : Function.Injective (ofPadicMeasureTempered p) :=
  (ofMeasureTempered_injective p ℚ_[p]).comp
    (AbstractMeasure.extendCoefficients_injective (algebraMap ℤ_[p] ℚ_[p])
      (norm_algebraMap_padicInt_le_one p) Subtype.val_injective)

/-- Canonical additive embedding $D(\mathbb{Z}_p^\times, \mathbb{Z}_p) \hookrightarrow
\mathcal{D}_0(\mathbb{Z}_p, \mathbb{Q}_p)$ via pushforward along
$\mathbb{Z}_p^\times \hookrightarrow \mathbb{Z}_p$. -/
def ofPadicUnitsMeasureTempered : D(ℤ_[p]ˣ, ℤ_[p]) →+ temperedDistSubmodule p ℚ_[p] 0 :=
  (ofPadicMeasureTempered p).comp
    (AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩).toAddMonoidHom

@[simp]
theorem amiceTransform_ofPadicUnitsMeasureTempered (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    TauCeti.LocallyAnalyticDistribution.amiceTransform (ofPadicUnitsMeasureTempered p ν).1 =
      PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
        (AbstractMeasure.unitsMeasureAmiceEquiv ν : ℤ_[p]⟦X⟧) := by
  change TauCeti.LocallyAnalyticDistribution.amiceTransform
      (ofPadicMeasureTempered p (AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ ν)).1 = _
  rw [amiceTransform_ofPadicMeasureTempered, AbstractMeasure.unitsMeasureAmiceEquiv_apply]

theorem ofPadicUnitsMeasureTempered_injective :
    Function.Injective (ofPadicUnitsMeasureTempered p) :=
  (ofPadicMeasureTempered_injective p).comp AbstractMeasure.map_unitsVal_injective

end PadicMeasureBridge

end TemperedDistributions

section Witnesses

/-- Non-vacuity and sharpness witness for tempered distributions: over $\mathbb{Q}_p$, there
exists a locally analytic distribution $\mu \in \mathcal{D}_1(\mathbb{Z}_p, \mathbb{Q}_p)$
(representing $\log(1 + X)$) that does **not** lie in $\mathcal{D}_0(\mathbb{Z}_p, \mathbb{Q}_p)$
and does not come from any continuous measure in $D(\mathbb{Z}_p, \mathbb{Q}_p)$. -/
theorem exists_temperedDist_order_one_not_order_zero (p : ℕ) [Fact p.Prime] :
    ∃ μ : TauCeti.LocallyAnalyticDistribution p ℚ_[p],
      μ ∈ temperedDistSubmodule p ℚ_[p] 1 ∧
      μ ∉ temperedDistSubmodule p ℚ_[p] 0 ∧
      TauCeti.LocallyAnalyticDistribution.amiceTransform μ = PowerSeries.log ℚ_[p] ∧
      μ ∉ LinearMap.range
        (TauCeti.LocallyAnalyticDistribution.ofMeasure (p := p) (K := ℚ_[p])) := by
  let μ : TauCeti.LocallyAnalyticDistribution p ℚ_[p] :=
    TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc p (PowerSeries.onOpenDisc_log (K := ℚ_[p]))
  have hA : TauCeti.LocallyAnalyticDistribution.amiceTransform μ = PowerSeries.log ℚ_[p] :=
    TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc p _
  refine ⟨μ, ?_, ?_, hA,
    TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc_log_notMem_range_ofMeasure (p := p)⟩
  · exact (mem_temperedDistSubmodule_iff_hasLogGrowthOrder p ℚ_[p] zero_le_one μ).mpr
      (hA ▸ hasLogGrowthOrder_one_log_padic p)
  · intro h0
    have hlog0 := (mem_temperedDistSubmodule_iff_hasLogGrowthOrder p ℚ_[p] le_rfl μ).mp h0
    rw [hA] at hlog0
    exact not_hasLogGrowthOrder_zero_log_padic p hlog0

end Witnesses

end SyntomicRegulator
