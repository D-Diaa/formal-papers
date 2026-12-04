/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RegularSturmLiouville
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regular Mixed-Endpoint Sturm–Liouville Eigenvalue Spectrum, Nodal Counts, and Orthonormality

Building on `PaperLib.Analysis.ODE.RegularSturmLiouville` (following Anton Zettl,
*Sturm-Liouville Theory*, Mathematical Surveys and Monographs, vol. 121, American Mathematical
Society, 2005, Chapter 4, Theorems 4.3.1 and 4.6.2), this module constructs the canonical
eigenvalue sequence `(λ_n)_{n ≥ 0}` and `L²([a, b], w)`-normalized eigenfunctions `(H_n)_{n ≥ 0}`
for regular mixed-endpoint Sturm–Liouville problems `-λ y''(t) = w(t) y(t)` on `(a, b)` with
`y'(a) = 0` and `y(b) = 0` under general integrable positive weights `w ∈ L¹([a, b])`, `w > 0` on
`(a, b)`:

1. **Canonical eigenvalues, strict decay, and Weyl asymptotic**:
   existence and uniqueness of `μ_n > 0` solving `θ_{μ_n}(b) = (n + 1/2) π`, positivity and strict
   decay `λ_0 > λ_1 > ⋯ → 0` of `λ_n = μ_n⁻¹`, and the Atkinson–Mingarelli Weyl eigenvalue limit
   `λ_n / ((∫_a^b √(w(t)) dt)² / ((n + 1/2) π)²) → 1`.
2. **Normalized eigenfunctions, simplicity, and exhaustive eigenpair classification**:
   Carathéodory (and classical when `w` is continuous on `(a, b)`) solution properties of `H_n`
   with `H_n(a) > 0`, equivalence between existence of a nontrivial solution at `λ` and
   `λ ∈ {λ_n : n ∈ ℕ}`, and one-dimensional eigenspace simplicity.
3. **Exact nodal oscillation, nodal characterization, and orthonormality**:
   exact interior nodal count `#{t ∈ (a, b) | H_n(t) = 0} = n` and half-open nodal count
   `#{t ∈ (a, b] | H_n(t) = 0} = n + 1`, unique identification `λ = λ_n` from `n` interior zeros,
   weighted `L²([a, b], w)` orthonormality, and derivative `L²([a, b])` orthogonality.
4. **Rolle derivative nodal interlacing and `[0, 1]` concrete witnesses**:
   general Rolle lower bound on `[a, b)`, exact derivative nodal count
   `#{t ∈ [a, b) | D_{[a, b]} H_n(t) = 0} = n + 1`, closed-form constant-weight (`w ≡ w₀ > 0` and
   `w ≡ 1`) eigenpairs, and the unbounded singular integrable weight
   `w_sing(t) = 1 / (4 √t)` on `(0, 1]` with `∫_0^1 √w_sing = 2/3`.

## Main declarations

* `ODE.slMixedEigenvalue`, `ODE.slMixedEigenvalue_pos`,
  `ODE.slMixedPruferPhase_inv_slMixedEigenvalue`,
  `ODE.slMixedEigenvalue_eq_iff`, `ODE.strictAnti_slMixedEigenvalue`,
  `ODE.tendsto_slMixedEigenvalue_atTop`, `ODE.tendsto_slMixedEigenvalue_weyl`.
* `ODE.slMixedNormalizedEigenfun`, `ODE.isCaratheodorySLMixedSol_slMixedNormalizedEigenfun`,
  `ODE.isClassicalSLMixedSol_slMixedNormalizedEigenfun`, `ODE.slMixedNormalizedEigenfun_left_pos`,
  `ODE.exists_nontrivial_isCaratheodorySLMixedSol_iff`,
  `ODE.exists_eqOn_const_mul_slMixedNormalizedEigenfun`.
* `ODE.finite_Ioo_slMixedNormalizedEigenfun_eq_zero`,
  `ODE.ncard_Ioo_slMixedNormalizedEigenfun_eq_zero`,
  `ODE.finite_Ioc_slMixedNormalizedEigenfun_eq_zero`,
  `ODE.ncard_Ioc_slMixedNormalizedEigenfun_eq_zero`,
  `ODE.eq_slMixedEigenvalue_of_ncard_Ioo_eq_zero`,
  `ODE.integral_slMixedNormalizedEigenfun_mul_weight`,
  `ODE.integral_derivWithin_slMixedNormalizedEigenfun_mul`.
* `ODE.exists_finset_Ico_deriv_eq_zero_of_finset_Ioo_eq_zero`,
  `ODE.ncard_Ico_deriv_eq_zero_ge_of_ncard_Ioo_eq_zero`,
  `ODE.finite_Ico_derivWithin_slMixedNormalizedEigenfun_eq_zero`,
  `ODE.ncard_Ico_derivWithin_slMixedNormalizedEigenfun_eq_zero`.
* `ODE.slMixedEigenvalue_const`, `ODE.eqOn_slMixedNormalizedEigenfun_const`,
  `ODE.slMixedEigenvalue_const_one`, `ODE.eqOn_slMixedNormalizedEigenfun_const_one`,
  `ODE.slSingularSqrtWeight`, `ODE.not_bddAbove_slSingularSqrtWeight`,
  `ODE.integrableOn_slSingularSqrtWeight`, `ODE.integral_sqrt_slSingularSqrtWeight`,
  `ODE.isClassicalSLMixedSol_slSingularSqrtWeight`,
  `ODE.tendsto_slMixedEigenvalue_slSingularSqrtWeight`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace ODE

/-! ### Trigonometric zero-set helpers and Prüfer endpoint surjectivity -/

section Helpers

private lemma half_nat_mul_pi_pos (n : ℕ) : 0 < ((n : ℝ) + 1 / 2) * Real.pi :=
  mul_pos (by positivity) Real.pi_pos

private lemma cos_half_int_mul_pi (k : ℤ) : Real.cos (((k : ℝ) + 1 / 2) * Real.pi) = 0 := by
  rw [add_mul, one_div, inv_mul_eq_div, Real.cos_add_pi_div_two,
    Real.sin_eq_zero_iff.mpr ⟨k, rfl⟩, neg_zero]

private lemma cos_half_nat_mul_pi (n : ℕ) : Real.cos (((n : ℝ) + 1 / 2) * Real.pi) = 0 := by
  simpa using cos_half_int_mul_pi (n : ℤ)

private lemma cos_eq_zero_iff_exists_int_half {x : ℝ} :
    Real.cos x = 0 ↔ ∃ k : ℤ, x = ((k : ℝ) + 1 / 2) * Real.pi := by
  constructor
  · intro hx
    have hsin : Real.sin (x + Real.pi / 2) = 0 := by rwa [Real.sin_add_pi_div_two]
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    refine ⟨m - 1, ?_⟩
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    exact cos_half_int_mul_pi k

private lemma cos_eq_zero_iff_mem_Ioo_half_pi {x : ℝ} {n : ℕ}
    (hx : x ∈ Ioo 0 (((n : ℝ) + 1 / 2) * Real.pi)) :
    Real.cos x = 0 ↔ ∃ j < n, x = ((j : ℝ) + 1 / 2) * Real.pi := by
  constructor
  · intro hcos
    obtain ⟨k, rfl⟩ := cos_eq_zero_iff_exists_int_half.mp hcos
    have hk_gt : ((-1 : ℤ) : ℝ) < (k : ℝ) := by
      have hpos : 0 < (k : ℝ) + 1 / 2 := (mul_pos_iff_of_pos_right Real.pi_pos).mp hx.1
      push_cast; linarith
    have hk_nn : 0 ≤ k := by have := Int.cast_lt.mp hk_gt; omega
    have hk_lt_r : (k : ℝ) < (n : ℝ) := by
      have hlt := (mul_lt_mul_iff_left₀ Real.pi_pos).mp hx.2
      linarith
    have hk_lt : k < (n : ℤ) := by exact_mod_cast hk_lt_r
    refine ⟨k.toNat, by omega, ?_⟩
    have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
    rw [hcast]
  · rintro ⟨j, -, rfl⟩
    exact cos_half_nat_mul_pi j

private lemma sin_eq_zero_iff_mem_Ico_half_pi {x : ℝ} {n : ℕ}
    (hx : x ∈ Ico 0 (((n : ℝ) + 1 / 2) * Real.pi)) :
    Real.sin x = 0 ↔ ∃ j < n + 1, x = (j : ℝ) * Real.pi := by
  constructor
  · intro hsin
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hk_nn_r : 0 ≤ (k : ℝ) :=
      nonneg_of_mul_nonneg_left (hk ▸ hx.1) Real.pi_pos
    have hk_nn : 0 ≤ k := by exact_mod_cast hk_nn_r
    have hk_lt_r : (k : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      have hlt := (mul_lt_mul_iff_left₀ Real.pi_pos).mp (hk.symm ▸ hx.2)
      push_cast; linarith
    have hk_lt : k < ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hk_lt_r
    refine ⟨k.toNat, by omega, ?_⟩
    have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
    rw [hcast, hk]
  · rintro ⟨j, -, rfl⟩
    exact Real.sin_eq_zero_iff.mpr ⟨(j : ℤ), by simp⟩

private lemma integral_sqrt_weight_pos {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) :
    0 < ∫ t in a..b, Real.sqrt (w t) := by
  have hf_int : IntegrableOn (fun t ↦ Real.sqrt (w t)) (Ioc a b) :=
    (integrableOn_sqrt_of_integrableOn hw_int).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hab.le,
    setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      hf_int]
  have hsub : Ioo a b ⊆ Function.support (fun t ↦ Real.sqrt (w t)) ∩ Ioc a b := fun t ht ↦
    ⟨(Real.sqrt_pos.mpr (hw_pos t ht)).ne', Ioo_subset_Ioc_self ht⟩
  have hvol : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hvol.trans_le (measure_mono hsub)

private lemma tendsto_slMixedPruferPhase_endpoint_atTop {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) :
    Tendsto (fun μ : ℝ ↦ slMixedPruferPhase w a b μ b) atTop atTop := by
  set I := ∫ t in a..b, Real.sqrt (w t)
  have hI : 0 < I := integral_sqrt_weight_pos hab hw_int hw_pos
  have hlim : Tendsto (fun μ : ℝ ↦ slMixedPruferPhase w a b μ b / Real.sqrt μ) atTop (𝓝 I) :=
    tendsto_slMixedPruferPhase_div_sqrt_atTop hab hw_int fun t ht ↦ (hw_pos t ht).le
  have hev := hlim.eventually (Ioi_mem_nhds (half_lt_self hI))
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  let M : ℝ := max (max M₀ 1) ((2 * max B 0 / I) ^ 2)
  refine ⟨M, fun μ hμ ↦ ?_⟩
  have hμ_M₀ : M₀ ≤ μ := ((le_max_left M₀ 1).trans (le_max_left _ _)).trans hμ
  have hμ_pos : 0 < μ :=
    lt_of_lt_of_le zero_lt_one (((le_max_right M₀ 1).trans (le_max_left _ _)).trans hμ)
  have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
  have hdiv : I / 2 < slMixedPruferPhase w a b μ b / Real.sqrt μ := hM₀ μ hμ_M₀
  have hmul : (I / 2) * Real.sqrt μ ≤ slMixedPruferPhase w a b μ b :=
    ((lt_div_iff₀ hsqrt_pos).mp hdiv).le
  have hsq : (2 * max B 0 / I) ^ 2 ≤ μ := (le_max_right _ _).trans hμ
  have hsqrt_ge : 2 * max B 0 / I ≤ Real.sqrt μ :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hB : B ≤ (I / 2) * (2 * max B 0 / I) := by
    have heq : (I / 2) * (2 * max B 0 / I) = max B 0 := by field_simp [hI.ne']
    exact (le_max_left B 0).trans_eq heq.symm
  exact (hB.trans (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity))).trans hmul

private lemma exists_pos_slMixedPruferPhase_endpoint_eq {w : ℝ → ℝ} {a b y : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (hy : 0 < y) :
    ∃ μ ∈ Ioi (0 : ℝ), slMixedPruferPhase w a b μ b = y := by
  have himg := intermediate_value_Ici (a := (0 : ℝ))
    (continuous_slMixedPruferPhase_endpoint hab.le hw_int).continuousOn
    (tendsto_slMixedPruferPhase_endpoint_atTop hab hw_int hw_pos)
  rw [slMixedPruferPhase_zero_endpoint hab.le hw_int] at himg
  obtain ⟨μ, hμ_nn, hμ_eq⟩ := himg hy.le
  refine ⟨μ, lt_of_le_of_ne hμ_nn fun h0 ↦ ?_, hμ_eq⟩
  dsimp only at hμ_eq
  rw [← h0, slMixedPruferPhase_zero_endpoint hab.le hw_int] at hμ_eq
  linarith

end Helpers

/-! ### Canonical mixed-endpoint eigenvalues, strict decay, and Weyl asymptotic -/

/-- The **`n`-th mixed-endpoint Sturm–Liouville eigenvalue** `λ_n = μ_n⁻¹ > 0` on `[a, b]`, where
`μ_n > 0` is the unique positive root of `slMixedPruferPhase w a b μ_n b = (n + 1/2) * π`
(guarded by
`0` outside valid data `a < b`, `w ∈ L¹([a, b])`, and `w > 0` on `(a, b)`). -/
noncomputable def slMixedEigenvalue (w : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if a < b ∧ IntegrableOn w (Icc a b) ∧ (∀ t ∈ Ioo a b, 0 < w t) then
    (Function.invFunOn (fun μ : ℝ ↦ slMixedPruferPhase w a b μ b) (Ioi 0)
      (((n : ℝ) + 1 / 2) * Real.pi))⁻¹
  else 0

/-- Definitional characterization of `ODE.slMixedEigenvalue` under valid data. -/
theorem slMixedEigenvalue_def {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    slMixedEigenvalue w a b n =
      (Function.invFunOn (fun μ : ℝ ↦ slMixedPruferPhase w a b μ b) (Ioi 0)
        (((n : ℝ) + 1 / 2) * Real.pi))⁻¹ := by
  rw [slMixedEigenvalue, ite_eq_left ⟨hab, hw_int, hw_pos⟩]

private lemma inv_slMixedEigenvalue_mem_and_eq {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    0 < (slMixedEigenvalue w a b n)⁻¹ ∧
      slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹ b = ((n : ℝ) + 1 / 2) * Real.pi := by
  have hex := exists_pos_slMixedPruferPhase_endpoint_eq hab hw_int hw_pos (half_nat_mul_pi_pos n)
  rw [slMixedEigenvalue_def hab hw_int hw_pos n, inv_inv]
  exact Function.invFunOn_pos hex

/-- Every mixed-endpoint Sturm–Liouville eigenvalue `λ_n` is strictly positive. -/
theorem slMixedEigenvalue_pos {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    0 < slMixedEigenvalue w a b n :=
  inv_pos.mp (inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n).1

/-- Prüfer phase specification `θ_{λ_n⁻¹}(b) = (n + 1/2) * π`. -/
theorem slMixedPruferPhase_inv_slMixedEigenvalue {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹ b = ((n : ℝ) + 1 / 2) * Real.pi :=
  (inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n).2

/-- Characterization of `λ = λ_n` for `λ > 0` via the Prüfer shooting endpoint. -/
theorem slMixedEigenvalue_eq_iff {w : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t)
    (hlam : 0 < lam) {n : ℕ} :
    lam = slMixedEigenvalue w a b n ↔
      slMixedPruferPhase w a b lam⁻¹ b = ((n : ℝ) + 1 / 2) * Real.pi := by
  constructor
  · rintro rfl
    exact slMixedPruferPhase_inv_slMixedEigenvalue hab hw_int hw_pos n
  · intro hphase
    have hspec := slMixedPruferPhase_inv_slMixedEigenvalue hab hw_int hw_pos n
    have hμ_pos := (inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n).1
    have hinj := (strictMonoOn_slMixedPruferPhase_endpoint hab hw_int hw_pos).injOn
    exact inv_inj.mp (hinj (inv_nonneg.mpr hlam.le) hμ_pos.le (hphase.trans hspec.symm))

/-- **Strict decay of mixed-endpoint eigenvalues**: `n < m → λ_m < λ_n`. -/
theorem strictAnti_slMixedEigenvalue {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) :
    StrictAnti (slMixedEigenvalue w a b) := by
  intro n m hnm
  have hmono := strictMonoOn_slMixedPruferPhase_endpoint hab hw_int hw_pos
  have hμn := inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n
  have hμm := inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos m
  have hlt_phase : slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹ b <
      slMixedPruferPhase w a b (slMixedEigenvalue w a b m)⁻¹ b := by
    rw [hμn.2, hμm.2]
    refine mul_lt_mul_of_pos_right ?_ Real.pi_pos
    have hcast : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hnm
    linarith
  have hμ_lt : (slMixedEigenvalue w a b n)⁻¹ < (slMixedEigenvalue w a b m)⁻¹ := by
    by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · exact hlt_phase.ne (congrArg (fun μ ↦ slMixedPruferPhase w a b μ b) heq.symm)
    · exact (hmono hμm.1.le hμn.1.le hlt).not_gt hlt_phase
  simpa only [inv_inv] using inv_strictAnti₀ hμn.1 hμ_lt

private lemma tendsto_inv_slMixedEigenvalue_atTop {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) :
    Tendsto (fun n : ℕ ↦ (slMixedEigenvalue w a b n)⁻¹) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let M' : ℝ := max M 0
  obtain ⟨N, hN⟩ := exists_nat_gt (slMixedPruferPhase w a b M' b / Real.pi)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hμn := inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n
  have hlt : slMixedPruferPhase w a b M' b <
      slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹ b := by
    rw [hμn.2]
    have h1 : slMixedPruferPhase w a b M' b < (N : ℝ) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp hN
    have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h3 : (N : ℝ) * Real.pi < ((n : ℝ) + 1 / 2) * Real.pi :=
      mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
    exact h1.trans h3
  have hM'_lt : M' < (slMixedEigenvalue w a b n)⁻¹ := by
    by_contra! hle
    rcases hle.eq_or_lt with heq | hgt
    · exact hlt.ne (congrArg (fun μ ↦ slMixedPruferPhase w a b μ b) heq.symm)
    · exact ((strictMonoOn_slMixedPruferPhase_endpoint hab hw_int hw_pos)
        hμn.1.le (le_max_right M 0) hgt).not_gt hlt
  exact (le_max_left M 0).trans hM'_lt.le

/-- Mixed-endpoint eigenvalues converge to `0` as `n → ∞`. -/
theorem tendsto_slMixedEigenvalue_atTop {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) :
    Tendsto (slMixedEigenvalue w a b) atTop (𝓝 0) := by
  simpa only [Function.comp_def, inv_inv] using
    tendsto_inv_atTop_zero.comp (tendsto_inv_slMixedEigenvalue_atTop hab hw_int hw_pos)

/-- **Weyl eigenvalue asymptotic for regular mixed-endpoint Sturm–Liouville problems**:
`λ_n / ((∫_a^b √(w(t)) dt)² / ((n + 1/2) * π)²) → 1` as `n → ∞`. -/
theorem tendsto_slMixedEigenvalue_weyl {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) :
    Tendsto (fun n : ℕ ↦ slMixedEigenvalue w a b n /
      ((∫ t in a..b, Real.sqrt (w t)) ^ 2 / (((n : ℝ) + 1 / 2) * Real.pi) ^ 2)) atTop (𝓝 1) := by
  set I := ∫ t in a..b, Real.sqrt (w t)
  have hI : 0 < I := integral_sqrt_weight_pos hab hw_int hw_pos
  have hcomp : Tendsto (fun n : ℕ ↦ slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹ b /
      Real.sqrt (slMixedEigenvalue w a b n)⁻¹) atTop (𝓝 I) :=
    (tendsto_slMixedPruferPhase_div_sqrt_atTop hab hw_int
      fun t ht ↦ (hw_pos t ht).le).comp (tendsto_inv_slMixedEigenvalue_atTop hab hw_int hw_pos)
  have hsq : Tendsto (fun n : ℕ ↦
      ((slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹ b /
        Real.sqrt (slMixedEigenvalue w a b n)⁻¹) ^ 2) / I ^ 2) atTop (𝓝 1) := by
    rw [← div_self (pow_ne_zero 2 hI.ne')]
    exact (hcomp.pow 2).div_const (I ^ 2)
  refine hsq.congr fun n ↦ ?_
  have hμn := inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n
  have hlam_pos : 0 < slMixedEigenvalue w a b n := slMixedEigenvalue_pos hab hw_int hw_pos n
  have hom_pos : 0 < ((n : ℝ) + 1 / 2) * Real.pi := half_nat_mul_pi_pos n
  rw [hμn.2, div_pow, Real.sq_sqrt hμn.1.le]
  generalize ((n : ℝ) + 1 / 2) * Real.pi = om at hom_pos ⊢
  field_simp [hI.ne', hlam_pos.ne', hom_pos.ne']

/-! ### Normalized eigenfunctions, simplicity, and exhaustive eigenpair classification -/

/-- The **`n`-th `L²([a, b], w)`-normalized mixed-endpoint Sturm–Liouville eigenfunction**
`H_n(t) = u_{λ_n⁻¹}(t) / √(∫_a^b u_{λ_n⁻¹}(s)² w(s) ds)` with `H_n(a) > 0`. -/
noncomputable def slMixedNormalizedEigenfun (w : ℝ → ℝ) (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ t /
    Real.sqrt (∫ s in a..b, slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ s ^ 2 * w s)

/-- Definitional unfolding of `ODE.slMixedNormalizedEigenfun`. -/
theorem slMixedNormalizedEigenfun_def (w : ℝ → ℝ) (a b : ℝ) (n : ℕ) (t : ℝ) :
    slMixedNormalizedEigenfun w a b n t =
      slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ t /
        Real.sqrt (∫ s in a..b,
          slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ s ^ 2 * w s) := by rfl

private lemma shooting_norm_sq_pos {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (μ : ℝ) :
    0 < ∫ s in a..b, slShootingSol w a b μ s ^ 2 * w s := by
  have hu_cont : ContinuousOn (slShootingSol w a b μ) (Icc a b) :=
    uIcc_of_le hab.le ▸ (slShooting_ac_and_deriv hab.le hw_int μ).1.continuousOn
  refine integral_sq_mul_weight_pos hab hw_int hw_pos hu_cont
    ⟨a, left_mem_Icc.mpr hab.le, ?_⟩
  simp [slShootingSol_initial]

/-- `ODE.slMixedNormalizedEigenfun w a b n` is a Carathéodory mixed-endpoint Sturm–Liouville
solution at `λ_n = ODE.slMixedEigenvalue w a b n`. -/
theorem isCaratheodorySLMixedSol_slMixedNormalizedEigenfun {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    IsCaratheodorySLMixedSol w a b (slMixedEigenvalue w a b n)
      (slMixedNormalizedEigenfun w a b n) := by
  have hcos : Real.cos (slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹ b) = 0 := by
    rw [slMixedPruferPhase_inv_slMixedEigenvalue hab hw_int hw_pos n]
    exact cos_half_nat_mul_pi n
  have hshoot := isCaratheodorySLMixedSol_slShootingSol hab hw_int
    (slMixedEigenvalue_pos hab hw_int hw_pos n) hcos
  have heq : slMixedNormalizedEigenfun w a b n = fun t ↦
      (Real.sqrt (∫ s in a..b,
        slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ s ^ 2 * w s))⁻¹ *
        slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ t := by
    ext t
    rw [slMixedNormalizedEigenfun_def, div_eq_inv_mul]
  rw [heq]
  exact hshoot.const_mul _

/-- When `w` is continuous on `(a, b)`, `ODE.slMixedNormalizedEigenfun w a b n` is a classical
mixed-endpoint Sturm–Liouville solution on `[a, b]`. -/
theorem isClassicalSLMixedSol_slMixedNormalizedEigenfun {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t)
    (hw_cont : ContinuousOn w (Ioo a b)) (n : ℕ) :
    IsClassicalSLMixedSol w a b (slMixedEigenvalue w a b n)
      (slMixedNormalizedEigenfun w a b n) :=
  (isCaratheodorySLMixedSol_iff_isClassicalSLMixedSol hw_int hw_cont).mp
    (isCaratheodorySLMixedSol_slMixedNormalizedEigenfun hab hw_int hw_pos n)

/-- Strict positivity `H_n(a) > 0` at the Neumann left endpoint. -/
theorem slMixedNormalizedEigenfun_left_pos {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    0 < slMixedNormalizedEigenfun w a b n a := by
  rw [slMixedNormalizedEigenfun_def, slShootingSol_initial]
  exact div_pos zero_lt_one (Real.sqrt_pos.mpr (shooting_norm_sq_pos hab hw_int hw_pos _))

/-- **Exhaustive eigenvalue classification**: a nontrivial Carathéodory mixed-endpoint solution
exists at `λ` if and only if `λ = λ_n` for some `n : ℕ`. -/
theorem exists_nontrivial_isCaratheodorySLMixedSol_iff {w : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) :
    (∃ y, IsCaratheodorySLMixedSol w a b lam y ∧ ¬ EqOn y 0 (Icc a b)) ↔
      ∃ n : ℕ, lam = slMixedEigenvalue w a b n := by
  constructor
  · rintro ⟨y, hy, hne⟩
    have hlam : 0 < lam := hy.2.1
    have hcos := (exists_nontrivial_isCaratheodorySLMixedSol_iff_cos_eq_zero hab hw_int hlam).mp
      ⟨y, hy, hne⟩
    obtain ⟨k, hk⟩ := cos_eq_zero_iff_exists_int_half.mp hcos
    have hpos : 0 < slMixedPruferPhase w a b lam⁻¹ b := by
      have hm := strictMonoOn_slMixedPruferPhase hab hw_int hw_pos (inv_pos.mpr hlam)
        (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
      rwa [slMixedPruferPhase_initial] at hm
    have hk_gt : ((-1 : ℤ) : ℝ) < (k : ℝ) := by
      have h1 : 0 < (k : ℝ) + 1 / 2 :=
        (mul_pos_iff_of_pos_right Real.pi_pos).mp (hk ▸ hpos)
      push_cast; linarith
    have hk_nn : 0 ≤ k := by have := Int.cast_lt.mp hk_gt; omega
    refine ⟨k.toNat, (slMixedEigenvalue_eq_iff hab hw_int hw_pos hlam).mpr ?_⟩
    have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
    rw [hcast, hk]
  · rintro ⟨n, rfl⟩
    refine ⟨slMixedNormalizedEigenfun w a b n,
      isCaratheodorySLMixedSol_slMixedNormalizedEigenfun hab hw_int hw_pos n, fun h0 ↦ ?_⟩
    exact (slMixedNormalizedEigenfun_left_pos hab hw_int hw_pos n).ne'
      (h0 (left_mem_Icc.mpr hab.le))

/-- **Simplicity of every mixed-endpoint eigenspace**: every Carathéodory solution at `λ_n` is a
scalar multiple of `H_n` on `[a, b]`. -/
theorem exists_eqOn_const_mul_slMixedNormalizedEigenfun {w y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) {n : ℕ}
    (hy : IsCaratheodorySLMixedSol w a b (slMixedEigenvalue w a b n) y) :
    ∃ c : ℝ, EqOn y (fun t ↦ c * slMixedNormalizedEigenfun w a b n t) (Icc a b) := by
  let S := Real.sqrt
    (∫ s in a..b, slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ s ^ 2 * w s)
  have hS : 0 < S := Real.sqrt_pos.mpr (shooting_norm_sq_pos hab hw_int hw_pos _)
  refine ⟨y a * S, fun t ht ↦ ?_⟩
  rw [(eq_mul_slShootingSol_of_isCaratheodorySLMixedSol hw_int hy).1 ht]
  dsimp only
  rw [slMixedNormalizedEigenfun_def]
  change y a * slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ t =
    y a * S * (slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ t / S)
  field_simp [hS.ne']

/-! ### Exact nodal counts, nodal characterization, and orthonormality -/

private lemma slMixedNormalizedEigenfun_eq_zero_iff_cos {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) (t : ℝ) :
    slMixedNormalizedEigenfun w a b n t = 0 ↔
      Real.cos (slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹ t) = 0 := by
  have hS : 0 < Real.sqrt
      (∫ s in a..b, slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ s ^ 2 * w s) :=
    Real.sqrt_pos.mpr (shooting_norm_sq_pos hab hw_int hw_pos _)
  have hr : 0 < slMixedPruferAmp w a b (slMixedEigenvalue w a b n)⁻¹ t :=
    slMixedPruferAmp_pos _ _ _ _ _
  rw [slMixedNormalizedEigenfun_def, slShootingSol_def, div_eq_zero_iff, mul_eq_zero]
  exact ⟨fun h ↦ (h.resolve_right hS.ne').resolve_left hr.ne', fun h ↦ Or.inl (Or.inr h)⟩

private lemma image_slMixedPruferPhase_Ioo_zero_set {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹ ''
        {t ∈ Ioo a b | slMixedNormalizedEigenfun w a b n t = 0} =
      (((Finset.range n).image fun j : ℕ ↦ ((j : ℝ) + 1 / 2) * Real.pi : Finset ℝ) : Set ℝ) := by
  set μ := (slMixedEigenvalue w a b n)⁻¹
  have hμ : 0 < μ := (inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n).1
  have hθ_b : slMixedPruferPhase w a b μ b = ((n : ℝ) + 1 / 2) * Real.pi :=
    slMixedPruferPhase_inv_slMixedEigenvalue hab hw_int hw_pos n
  have hmono := strictMonoOn_slMixedPruferPhase hab hw_int hw_pos hμ
  have hcont := continuousOn_slMixedPruferPhase hab.le hw_int μ
  ext y
  simp only [mem_image, mem_ofPred_eq, Finset.coe_image, Finset.coe_range, mem_Iio]
  constructor
  · rintro ⟨t, ⟨ht, hz⟩, rfl⟩
    have hlt_a : 0 < slMixedPruferPhase w a b μ t := by
      simpa only [slMixedPruferPhase_initial] using
        hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self ht) ht.1
    have hlt_b : slMixedPruferPhase w a b μ t < ((n : ℝ) + 1 / 2) * Real.pi :=
      hθ_b ▸ hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hab.le) ht.2
    obtain ⟨j, hj, heq⟩ := (cos_eq_zero_iff_mem_Ioo_half_pi ⟨hlt_a, hlt_b⟩).mp
      ((slMixedNormalizedEigenfun_eq_zero_iff_cos hab hw_int hw_pos n t).mp hz)
    exact ⟨j, hj, heq.symm⟩
  · rintro ⟨j, hj, rfl⟩
    have hy_pos : 0 < ((j : ℝ) + 1 / 2) * Real.pi := half_nat_mul_pi_pos j
    have hy_lt : ((j : ℝ) + 1 / 2) * Real.pi < ((n : ℝ) + 1 / 2) * Real.pi := by
      refine mul_lt_mul_of_pos_right ?_ Real.pi_pos
      have hcast : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hj
      linarith
    have himg := intermediate_value_Icc hab.le hcont
    rw [slMixedPruferPhase_initial, hθ_b] at himg
    obtain ⟨t, ht_icc, ht_eq⟩ := himg ⟨hy_pos.le, hy_lt.le⟩
    have hta : a < t := lt_of_le_of_ne ht_icc.1 fun h ↦ by
      rw [← h, slMixedPruferPhase_initial] at ht_eq; linarith
    have htb : t < b := lt_of_le_of_ne ht_icc.2 fun h ↦ by
      rw [h, hθ_b] at ht_eq; linarith
    refine ⟨t, ⟨⟨hta, htb⟩, (slMixedNormalizedEigenfun_eq_zero_iff_cos hab hw_int hw_pos n t).mpr
      ?_⟩, ht_eq⟩
    rw [ht_eq]
    exact cos_half_nat_mul_pi j

/-- Finiteness of the interior nodal set `{t ∈ (a, b) | H_n(t) = 0}`. -/
theorem finite_Ioo_slMixedNormalizedEigenfun_eq_zero {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    {t ∈ Ioo a b | slMixedNormalizedEigenfun w a b n t = 0}.Finite := by
  have hμ := (inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n).1
  have hinj : InjOn (slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹)
      {t ∈ Ioo a b | slMixedNormalizedEigenfun w a b n t = 0} :=
    (strictMonoOn_slMixedPruferPhase hab hw_int hw_pos hμ).injOn.mono
      fun _ ht ↦ Ioo_subset_Icc_self ht.1
  refine Finite.of_finite_image ?_ hinj
  rw [image_slMixedPruferPhase_Ioo_zero_set hab hw_int hw_pos n]
  exact Finset.finite_toSet _

/-- **Exact interior nodal count**: `H_n` has exactly `n` zeros in `(a, b)`. -/
theorem ncard_Ioo_slMixedNormalizedEigenfun_eq_zero {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    {t ∈ Ioo a b | slMixedNormalizedEigenfun w a b n t = 0}.ncard = n := by
  have hμ := (inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n).1
  have hinj : InjOn (slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹)
      {t ∈ Ioo a b | slMixedNormalizedEigenfun w a b n t = 0} :=
    (strictMonoOn_slMixedPruferPhase hab hw_int hw_pos hμ).injOn.mono
      fun _ ht ↦ Ioo_subset_Icc_self ht.1
  rw [← hinj.ncard_image, image_slMixedPruferPhase_Ioo_zero_set hab hw_int hw_pos n,
    Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  have h1 := mul_right_cancel₀ Real.pi_ne_zero hij
  have h2 : (i : ℝ) = (j : ℝ) := by linarith
  exact Nat.cast_injective h2

private lemma Ioc_slMixedNormalizedEigenfun_eq_insert {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    {t ∈ Ioc a b | slMixedNormalizedEigenfun w a b n t = 0} =
      insert b {t ∈ Ioo a b | slMixedNormalizedEigenfun w a b n t = 0} := by
  have hb0 : slMixedNormalizedEigenfun w a b n b = 0 :=
    (isCaratheodorySLMixedSol_slMixedNormalizedEigenfun hab hw_int hw_pos
      n).2.2.choose_spec.2.2.2.2.1
  ext t
  simp only [mem_ofPred_eq, mem_insert_iff, mem_Ioc, mem_Ioo]
  constructor
  · rintro ⟨⟨hta, htb⟩, hz⟩
    rcases eq_or_lt_of_le htb with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hta, hlt⟩, hz⟩
  · rintro (rfl | ⟨⟨hta, htb⟩, hz⟩)
    · exact ⟨⟨hab, le_rfl⟩, hb0⟩
    · exact ⟨⟨hta, htb.le⟩, hz⟩

/-- Finiteness of the half-open nodal set `{t ∈ (a, b] | H_n(t) = 0}`. -/
theorem finite_Ioc_slMixedNormalizedEigenfun_eq_zero {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    {t ∈ Ioc a b | slMixedNormalizedEigenfun w a b n t = 0}.Finite := by
  rw [Ioc_slMixedNormalizedEigenfun_eq_insert hab hw_int hw_pos n]
  exact (finite_Ioo_slMixedNormalizedEigenfun_eq_zero hab hw_int hw_pos n).insert b

/-- **Exact half-open nodal count**: `H_n` has `n + 1` zeros in `(a, b]`. -/
theorem ncard_Ioc_slMixedNormalizedEigenfun_eq_zero {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    {t ∈ Ioc a b | slMixedNormalizedEigenfun w a b n t = 0}.ncard = n + 1 := by
  have hb_notMem : b ∉ {t ∈ Ioo a b | slMixedNormalizedEigenfun w a b n t = 0} :=
    fun hb ↦ hb.1.2.false
  rw [Ioc_slMixedNormalizedEigenfun_eq_insert hab hw_int hw_pos n,
    Set.ncard_insert_of_notMem hb_notMem
      (finite_Ioo_slMixedNormalizedEigenfun_eq_zero hab hw_int hw_pos n),
    ncard_Ioo_slMixedNormalizedEigenfun_eq_zero hab hw_int hw_pos n]

/-- **Nodal characterization of `λ_n`**: any nontrivial Carathéodory mixed-endpoint solution at
`λ` whose interior zero set on `(a, b)` has cardinality `n` satisfies `λ = λ_n`. -/
theorem eq_slMixedEigenvalue_of_ncard_Ioo_eq_zero {w y : ℝ → ℝ} {a b lam : ℝ} {n : ℕ}
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t)
    (hy : IsCaratheodorySLMixedSol w a b lam y) (hne : ¬ EqOn y 0 (Icc a b))
    (hcard : {t ∈ Ioo a b | y t = 0}.ncard = n) :
    lam = slMixedEigenvalue w a b n := by
  have hab : a < b := hy.1
  obtain ⟨m, rfl⟩ := (exists_nontrivial_isCaratheodorySLMixedSol_iff hab hw_int hw_pos).mp
    ⟨y, hy, hne⟩
  obtain ⟨c, hc_eq⟩ := exists_eqOn_const_mul_slMixedNormalizedEigenfun hab hw_int hw_pos hy
  have hc_ne : c ≠ 0 := fun hc0 ↦ hne fun t ht ↦ by simp [hc_eq ht, hc0]
  have hset : {t ∈ Ioo a b | y t = 0} =
      {t ∈ Ioo a b | slMixedNormalizedEigenfun w a b m t = 0} := by
    ext t
    simp only [mem_ofPred_eq]
    refine and_congr_right fun ht ↦ ?_
    rw [hc_eq (Ioo_subset_Icc_self ht), mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hc_ne, Or.inr⟩
  have hm_eq : m = n := by
    rw [← ncard_Ioo_slMixedNormalizedEigenfun_eq_zero hab hw_int hw_pos m, ← hset, hcard]
  rw [hm_eq]

/-- **Weighted `L²([a, b], w)` orthonormality** of `(H_n)_{n ≥ 0}`. -/
theorem integral_slMixedNormalizedEigenfun_mul_weight {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n m : ℕ) :
    (∫ t in a..b, slMixedNormalizedEigenfun w a b n t *
      slMixedNormalizedEigenfun w a b m t * w t) = if n = m then 1 else 0 := by
  split_ifs with hnm
  · subst hnm
    set N := ∫ s in a..b, slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ s ^ 2 * w s
    have hN : 0 < N := shooting_norm_sq_pos hab hw_int hw_pos _
    have hcongr : ∀ t : ℝ, slMixedNormalizedEigenfun w a b n t *
        slMixedNormalizedEigenfun w a b n t * w t =
        N⁻¹ * (slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ t ^ 2 * w t) := fun t ↦ by
      rw [slMixedNormalizedEigenfun_def]
      change (slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ t / Real.sqrt N) *
        (slShootingSol w a b (slMixedEigenvalue w a b n)⁻¹ t / Real.sqrt N) * w t = _
      rw [div_mul_div_comm, ← sq (Real.sqrt N), Real.sq_sqrt hN.le]
      ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hN.ne'
  · exact integral_mul_weight_eq_zero_of_ne
      (isCaratheodorySLMixedSol_slMixedNormalizedEigenfun hab hw_int hw_pos n)
      (isCaratheodorySLMixedSol_slMixedNormalizedEigenfun hab hw_int hw_pos m)
      ((strictAnti_slMixedEigenvalue hab hw_int hw_pos).injective.ne hnm)

/-- **Derivative `L²([a, b])` orthogonality** of `(H_n)_{n ≥ 0}`. -/
theorem integral_derivWithin_slMixedNormalizedEigenfun_mul {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n m : ℕ) :
    (∫ t in a..b, derivWithin (slMixedNormalizedEigenfun w a b n) (Icc a b) t *
      derivWithin (slMixedNormalizedEigenfun w a b m) (Icc a b) t) =
      if n = m then (slMixedEigenvalue w a b n)⁻¹ else 0 := by
  rw [integral_derivWithin_mul_eq_inv_mul_integral_weight
      (isCaratheodorySLMixedSol_slMixedNormalizedEigenfun hab hw_int hw_pos n)
      (isCaratheodorySLMixedSol_slMixedNormalizedEigenfun hab hw_int hw_pos m),
    integral_slMixedNormalizedEigenfun_mul_weight hab hw_int hw_pos n m]
  split_ifs <;> simp

/-! ### Rolle derivative nodal interlacing and exact derivative nodal count -/

private lemma exists_finset_rolle_aux {H H' : ℝ → ℝ} {a₀ b : ℝ}
    (hderiv : ∀ t ∈ Icc a₀ b, HasDerivWithinAt H (H' t) (Icc a₀ b) t) (hHb : H b = 0) :
    ∀ (k : ℕ) {c : ℝ}, c ∈ Ico a₀ b → H' c = 0 → ∀ S : Finset ℝ, S.card = k →
      (∀ t ∈ S, t ∈ Ioo c b ∧ H t = 0) →
      ∃ Z : Finset ℝ, Z.card = k + 1 ∧ ∀ t ∈ Z, t ∈ Ico c b ∧ H' t = 0
  | 0, c, hc, hHc, _, _, _ =>
      ⟨{c}, by simp, fun t ht ↦ by
        rw [Finset.mem_singleton.mp ht]; exact ⟨⟨le_rfl, hc.2⟩, hHc⟩⟩
  | k + 1, c, hc, hHc, S, hcard, hS => by
      have hSn : S.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos k)
      let x₁ : ℝ := S.min' hSn
      have hx₁_mem : x₁ ∈ S := S.min'_mem hSn
      have hx₁ : x₁ ∈ Ioo c b ∧ H x₁ = 0 := hS x₁ hx₁_mem
      let S' : Finset ℝ := S.erase x₁
      have hS'_card : S'.card = k := by
        simpa [S', hcard] using Finset.card_erase_of_mem hx₁_mem
      let x₂ : ℝ := if h' : S'.Nonempty then S'.min' h' else b
      have hx₂_props : x₁ < x₂ ∧ x₂ ≤ b ∧ H x₂ = 0 := by
        dsimp only [x₂]
        split_ifs with h'
        · have hm : S'.min' h' ∈ S' := S'.min'_mem h'
          have hmS : S'.min' h' ∈ S := Finset.mem_of_mem_erase hm
          have hne : S'.min' h' ≠ x₁ := Finset.ne_of_mem_erase hm
          exact ⟨lt_of_le_of_ne (S.min'_le _ hmS) hne.symm, (hS _ hmS).1.2.le, (hS _ hmS).2⟩
        · exact ⟨hx₁.1.2, le_rfl, hHb⟩
      have hH_cont : ContinuousOn H (Icc x₁ x₂) := fun t ht ↦
        ((hderiv t ⟨hc.1.trans (hx₁.1.1.le.trans ht.1),
          ht.2.trans hx₂_props.2.1⟩).continuousWithinAt).mono
          (Icc_subset_Icc (hc.1.trans hx₁.1.1.le) hx₂_props.2.1)
      have hH_ioo : ∀ t ∈ Ioo x₁ x₂, HasDerivAt H (H' t) t := fun t ht ↦ by
        have ht_oo : t ∈ Ioo a₀ b :=
          ⟨hc.1.trans_lt (hx₁.1.1.trans ht.1), ht.2.trans_le hx₂_props.2.1⟩
        exact (hderiv t (Ioo_subset_Icc_self ht_oo)).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
      obtain ⟨ξ, hξ_ioo, hH'ξ⟩ :=
        exists_hasDerivAt_eq_zero hx₂_props.1 hH_cont (hx₁.2.trans hx₂_props.2.2.symm) hH_ioo
      have hξ_ico : ξ ∈ Ico a₀ b :=
        ⟨hc.1.trans (hx₁.1.1.trans hξ_ioo.1).le, hξ_ioo.2.trans_le hx₂_props.2.1⟩
      have hS'_sub : ∀ t ∈ S', t ∈ Ioo ξ b ∧ H t = 0 := fun t ht ↦ by
        have h' : S'.Nonempty := ⟨t, ht⟩
        have hx₂_le : x₂ ≤ t := by simp only [x₂, dite_eq_left h']; exact S'.min'_le t ht
        have htS : t ∈ S := Finset.mem_of_mem_erase ht
        exact ⟨⟨hξ_ioo.2.trans_le hx₂_le, (hS t htS).1.2⟩, (hS t htS).2⟩
      obtain ⟨Z', hZ'_card, hZ'_mem⟩ :=
        exists_finset_rolle_aux hderiv hHb k hξ_ico hH'ξ S' hS'_card hS'_sub
      have hc_lt_ξ : c < ξ := hx₁.1.1.trans hξ_ioo.1
      have hc_notMem : c ∉ Z' := fun hm ↦ hc_lt_ξ.not_ge (hZ'_mem c hm).1.1
      refine ⟨insert c Z', by rw [Finset.card_insert_of_notMem hc_notMem, hZ'_card], fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact ⟨⟨le_rfl, hc.2⟩, hHc⟩
      · exact ⟨⟨hc_lt_ξ.le.trans (hZ'_mem t ht').1.1, (hZ'_mem t ht').1.2⟩, (hZ'_mem t ht').2⟩

/-- **General Rolle derivative nodal interlacing on `[a, b)`**: if `H` has derivative `H'` within
`[a, b]` on `[a, b]` with `H'(a) = 0` and `H(b) = 0`, then every finite subset `S` of interior
zeros of `H` in `(a, b)` induces at least `S.card + 1` distinct zeros of `H'` in `[a, b)`. -/
theorem exists_finset_Ico_deriv_eq_zero_of_finset_Ioo_eq_zero {H H' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt H (H' t) (Icc a b) t)
    (hHa : H' a = 0) (hHb : H b = 0) {S : Finset ℝ}
    (hS : ∀ t ∈ S, t ∈ Ioo a b ∧ H t = 0) :
    ∃ Z : Finset ℝ, Z.card = S.card + 1 ∧ ∀ t ∈ Z, t ∈ Ico a b ∧ H' t = 0 :=
  exists_finset_rolle_aux hderiv hHb S.card ⟨le_rfl, hab⟩ hHa S rfl hS

/-- Cardinality form of Rolle derivative nodal interlacing on `[a, b)`. -/
theorem ncard_Ico_deriv_eq_zero_ge_of_ncard_Ioo_eq_zero {H H' : ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hab : a < b) (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt H (H' t) (Icc a b) t)
    (hHa : H' a = 0) (hHb : H b = 0)
    (hS_fin : {t ∈ Ioo a b | H t = 0}.Finite) (hS_card : {t ∈ Ioo a b | H t = 0}.ncard = n)
    (hZ_fin : {t ∈ Ico a b | H' t = 0}.Finite) :
    n + 1 ≤ {t ∈ Ico a b | H' t = 0}.ncard := by
  obtain ⟨Z, hZ_card, hZ_sub⟩ := exists_finset_Ico_deriv_eq_zero_of_finset_Ioo_eq_zero hab hderiv
    hHa hHb (S := hS_fin.toFinset) fun t ht ↦ hS_fin.mem_toFinset.mp ht
  have hScard : hS_fin.toFinset.card = n := by
    rwa [← Set.ncard_eq_toFinset_card _ hS_fin]
  have hsub : (Z : Set ℝ) ⊆ {t ∈ Ico a b | H' t = 0} := fun t ht ↦ hZ_sub t ht
  calc
    n + 1 = Z.card := (hZ_card.trans (congrArg (· + 1) hScard)).symm
    _ = (Z : Set ℝ).ncard := (Set.ncard_coe_finset Z).symm
    _ ≤ {t ∈ Ico a b | H' t = 0}.ncard := Set.ncard_le_ncard hsub hZ_fin

private lemma derivWithin_slMixedNormalizedEigenfun_eq_zero_iff_sin {w : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin (slMixedNormalizedEigenfun w a b n) (Icc a b) t = 0 ↔
      Real.sin (slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹ t) = 0 := by
  have hy := isCaratheodorySLMixedSol_slMixedNormalizedEigenfun hab hw_int hw_pos n
  have hdw := (eq_mul_slShootingSol_of_isCaratheodorySLMixedSol hw_int hy).2 ht
  have hya : slMixedNormalizedEigenfun w a b n a ≠ 0 :=
    (slMixedNormalizedEigenfun_left_pos hab hw_int hw_pos n).ne'
  have hr : slMixedPruferAmp w a b (slMixedEigenvalue w a b n)⁻¹ t ≠ 0 :=
    (slMixedPruferAmp_pos _ _ _ _ _).ne'
  rw [hdw]
  dsimp only
  rw [slShootingDeriv_def, mul_eq_zero, mul_eq_zero, neg_eq_zero]
  exact ⟨fun h ↦ (h.resolve_left hya).resolve_left hr, fun h ↦ Or.inr (Or.inr h)⟩

private lemma image_slMixedPruferPhase_Ico_deriv_zero_set {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹ ''
        {t ∈ Ico a b | derivWithin (slMixedNormalizedEigenfun w a b n) (Icc a b) t = 0} =
      (((Finset.range (n + 1)).image fun j : ℕ ↦ (j : ℝ) * Real.pi : Finset ℝ) : Set ℝ) := by
  set μ := (slMixedEigenvalue w a b n)⁻¹
  have hμ : 0 < μ := (inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n).1
  have hθ_b : slMixedPruferPhase w a b μ b = ((n : ℝ) + 1 / 2) * Real.pi :=
    slMixedPruferPhase_inv_slMixedEigenvalue hab hw_int hw_pos n
  have hmono := strictMonoOn_slMixedPruferPhase hab hw_int hw_pos hμ
  have hcont := continuousOn_slMixedPruferPhase hab.le hw_int μ
  ext y
  simp only [mem_image, mem_ofPred_eq, Finset.coe_image, Finset.coe_range, mem_Iio]
  constructor
  · rintro ⟨t, ⟨ht, hz⟩, rfl⟩
    have hge_a : 0 ≤ slMixedPruferPhase w a b μ t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · simp
      · exact (slMixedPruferPhase_initial w a b μ ▸
          hmono (left_mem_Icc.mpr hab.le) (Ico_subset_Icc_self ht) hlt).le
    have hlt_b : slMixedPruferPhase w a b μ t < ((n : ℝ) + 1 / 2) * Real.pi :=
      hθ_b ▸ hmono (Ico_subset_Icc_self ht) (right_mem_Icc.mpr hab.le) ht.2
    obtain ⟨j, hj, heq⟩ := (sin_eq_zero_iff_mem_Ico_half_pi ⟨hge_a, hlt_b⟩).mp
      ((derivWithin_slMixedNormalizedEigenfun_eq_zero_iff_sin hab hw_int hw_pos n
        (Ico_subset_Icc_self ht)).mp hz)
    exact ⟨j, hj, heq.symm⟩
  · rintro ⟨j, hj, rfl⟩
    have hy_nn : 0 ≤ (j : ℝ) * Real.pi := by positivity
    have hy_lt : (j : ℝ) * Real.pi < ((n : ℝ) + 1 / 2) * Real.pi := by
      refine mul_lt_mul_of_pos_right ?_ Real.pi_pos
      have hle : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hj)
      linarith
    have himg := intermediate_value_Icc hab.le hcont
    rw [slMixedPruferPhase_initial, hθ_b] at himg
    obtain ⟨t, ht_icc, ht_eq⟩ := himg ⟨hy_nn, hy_lt.le⟩
    have htb : t < b := lt_of_le_of_ne ht_icc.2 fun h ↦ by
      rw [h, hθ_b] at ht_eq; linarith
    refine ⟨t, ⟨⟨ht_icc.1, htb⟩,
      (derivWithin_slMixedNormalizedEigenfun_eq_zero_iff_sin hab hw_int hw_pos n ht_icc).mpr
        ?_⟩, ht_eq⟩
    rw [ht_eq]
    exact Real.sin_eq_zero_iff.mpr ⟨(j : ℤ), by simp⟩

/-- Finiteness of the half-open derivative nodal set `{t ∈ [a, b) | D_{[a, b]} H_n(t) = 0}`. -/
theorem finite_Ico_derivWithin_slMixedNormalizedEigenfun_eq_zero {w : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    {t ∈ Ico a b | derivWithin (slMixedNormalizedEigenfun w a b n) (Icc a b) t = 0}.Finite := by
  have hμ := (inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n).1
  have hinj : InjOn (slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹)
      {t ∈ Ico a b | derivWithin (slMixedNormalizedEigenfun w a b n) (Icc a b) t = 0} :=
    (strictMonoOn_slMixedPruferPhase hab hw_int hw_pos hμ).injOn.mono
      fun _ ht ↦ Ico_subset_Icc_self ht.1
  refine Finite.of_finite_image ?_ hinj
  rw [image_slMixedPruferPhase_Ico_deriv_zero_set hab hw_int hw_pos n]
  exact Finset.finite_toSet _

/-- **Exact derivative nodal count**: `D_{[a, b]} H_n` has `n + 1` zeros in `[a, b)`. -/
theorem ncard_Ico_derivWithin_slMixedNormalizedEigenfun_eq_zero {w : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hw_int : IntegrableOn w (Icc a b)) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (n : ℕ) :
    {t ∈ Ico a b | derivWithin (slMixedNormalizedEigenfun w a b n) (Icc a b) t = 0}.ncard =
      n + 1 := by
  have hμ := (inv_slMixedEigenvalue_mem_and_eq hab hw_int hw_pos n).1
  have hinj : InjOn (slMixedPruferPhase w a b (slMixedEigenvalue w a b n)⁻¹)
      {t ∈ Ico a b | derivWithin (slMixedNormalizedEigenfun w a b n) (Icc a b) t = 0} :=
    (strictMonoOn_slMixedPruferPhase hab hw_int hw_pos hμ).injOn.mono
      fun _ ht ↦ Ico_subset_Icc_self ht.1
  rw [← hinj.ncard_image, image_slMixedPruferPhase_Ico_deriv_zero_set hab hw_int hw_pos n,
    Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  exact Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hij)

/-! ### Constant-weight and unbounded singular integrable witnesses on `[0, 1]` -/

private lemma isCaratheodorySLMixedSol_const_cos {w₀ : ℝ} (hw₀ : 0 < w₀) (n : ℕ) :
    IsCaratheodorySLMixedSol (fun _ ↦ w₀) 0 1
      (w₀ / (((n : ℝ) + 1 / 2) * Real.pi) ^ 2)
      (fun t ↦ Real.sqrt (2 / w₀) * Real.cos ((((n : ℝ) + 1 / 2) * Real.pi) * t)) := by
  let om : ℝ := ((n : ℝ) + 1 / 2) * Real.pi
  have hom : 0 < om := half_nat_mul_pi_pos n
  let A : ℝ := Real.sqrt (2 / w₀)
  let y : ℝ → ℝ := fun t ↦ A * Real.cos (om * t)
  have hd1 : ∀ t : ℝ, HasDerivAt y (-A * om * Real.sin (om * t)) t := fun t ↦ by
    refine (((Real.hasDerivAt_cos (om * t)).comp t
      ((hasDerivAt_id t).const_mul om)).const_mul A).congr_deriv ?_
    ring
  have hderiv_y : deriv y = fun t ↦ -A * om * Real.sin (om * t) := funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv y) (-A * om ^ 2 * Real.cos (om * t)) t := fun t ↦ by
    rw [hderiv_y]
    refine (((Real.hasDerivAt_sin (om * t)).comp t
      ((hasDerivAt_id t).const_mul om)).const_mul (-A * om)).congr_deriv ?_
    ring
  have hy_cd : ContDiff ℝ (⊤ : ℕ∞ω) y :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hw_int : IntegrableOn (fun _ : ℝ ↦ w₀) (Icc 0 1) := continuousOn_const.integrableOn_Icc
  refine (isCaratheodorySLMixedSol_iff_isClassicalSLMixedSol hw_int continuousOn_const).mpr ?_
  refine ⟨zero_lt_one, by positivity, (hy_cd.of_le le_top).contDiffOn,
    (hy_cd.of_le le_top).contDiffOn, fun t _ ↦ ?_, ?_, ?_⟩
  · change -(w₀ / om ^ 2) * deriv (deriv y) t = w₀ * (A * Real.cos (om * t))
    rw [(hd2 t).deriv]
    field_simp [hom.ne']
  · rw [(hd1 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]
    simp
  · dsimp only [y, om]
    rw [mul_one, cos_half_nat_mul_pi, mul_zero]

/-- **Closed-form mixed-endpoint eigenvalues for constant positive weight `w ≡ w₀ > 0` on
`[0, 1]`**: `λ_n = w₀ / ((n + 1/2) * π)²`. -/
theorem slMixedEigenvalue_const {w₀ : ℝ} (hw₀ : 0 < w₀) (n : ℕ) :
    slMixedEigenvalue (fun _ ↦ w₀) 0 1 n = w₀ / (((n : ℝ) + 1 / 2) * Real.pi) ^ 2 := by
  let om : ℝ := ((n : ℝ) + 1 / 2) * Real.pi
  have hom : 0 < om := half_nat_mul_pi_pos n
  let A : ℝ := Real.sqrt (2 / w₀)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  let y : ℝ → ℝ := fun t ↦ A * Real.cos (om * t)
  have hw_int : IntegrableOn (fun _ : ℝ ↦ w₀) (Icc 0 1) := continuousOn_const.integrableOn_Icc
  have hy := isCaratheodorySLMixedSol_const_cos hw₀ n
  have hne : ¬ EqOn y 0 (Icc 0 1) := fun h0 ↦ by
    have h := h0 (left_mem_Icc.mpr zero_le_one)
    simp only [y, mul_zero, Real.cos_zero, mul_one, Pi.zero_apply] at h
    exact hA.ne' h
  symm
  refine eq_slMixedEigenvalue_of_ncard_Ioo_eq_zero hw_int (fun _ _ ↦ hw₀) hy hne ?_
  have himg : (fun t : ℝ ↦ om * t) '' {t ∈ Ioo (0 : ℝ) 1 | y t = 0} =
      (((Finset.range n).image fun j : ℕ ↦ ((j : ℝ) + 1 / 2) * Real.pi : Finset ℝ) : Set ℝ) := by
    ext z
    simp only [mem_image, mem_ofPred_eq, Finset.coe_image, Finset.coe_range, mem_Iio, y,
      mul_eq_zero]
    constructor
    · rintro ⟨t, ⟨⟨ht0, ht1⟩, hz⟩, rfl⟩
      have hcos : Real.cos (om * t) = 0 := hz.resolve_left hA.ne'
      have hz_ioo : om * t ∈ Ioo 0 om :=
        ⟨mul_pos hom ht0, by simpa only [mul_one] using mul_lt_mul_of_pos_left ht1 hom⟩
      obtain ⟨j, hj, heq⟩ := (cos_eq_zero_iff_mem_Ioo_half_pi hz_ioo).mp hcos
      exact ⟨j, hj, heq.symm⟩
    · rintro ⟨j, hj, rfl⟩
      let u : ℝ := (((j : ℝ) + 1 / 2) * Real.pi) / om
      have hu0 : 0 < u := div_pos (half_nat_mul_pi_pos j) hom
      have hu1 : u < 1 := (div_lt_one hom).mpr (by
        refine mul_lt_mul_of_pos_right ?_ Real.pi_pos
        have hcast : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hj
        linarith)
      refine ⟨u, ⟨⟨hu0, hu1⟩, Or.inr ?_⟩, mul_div_cancel₀ _ hom.ne'⟩
      rw [mul_div_cancel₀ _ hom.ne']
      exact cos_half_nat_mul_pi j
  have hinj : InjOn (fun t : ℝ ↦ om * t) {t ∈ Ioo (0 : ℝ) 1 | y t = 0} :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hom.ne' h
  rw [← hinj.ncard_image, himg, Set.ncard_coe_finset, Finset.card_image_of_injective,
    Finset.card_range]
  intro i j hij
  have h1 := mul_right_cancel₀ Real.pi_ne_zero hij
  have h2 : (i : ℝ) = (j : ℝ) := by linarith
  exact Nat.cast_injective h2

/-- **Closed-form normalized eigenfunctions for constant positive weight `w ≡ w₀ > 0` on
`[0, 1]`**: `H_n(t) = √(2 / w₀) * cos(((n + 1/2) * π) * t)` on `[0, 1]`. -/
theorem eqOn_slMixedNormalizedEigenfun_const {w₀ : ℝ} (hw₀ : 0 < w₀) (n : ℕ) :
    EqOn (slMixedNormalizedEigenfun (fun _ ↦ w₀) 0 1 n)
      (fun t ↦ Real.sqrt (2 / w₀) * Real.cos ((((n : ℝ) + 1 / 2) * Real.pi) * t)) (Icc 0 1) := by
  let om : ℝ := ((n : ℝ) + 1 / 2) * Real.pi
  have hom : 0 < om := half_nat_mul_pi_pos n
  let y : ℝ → ℝ := fun t ↦ Real.sqrt (2 / w₀) * Real.cos (om * t)
  have hw_int : IntegrableOn (fun _ : ℝ ↦ w₀) (Icc 0 1) := continuousOn_const.integrableOn_Icc
  have hy : IsCaratheodorySLMixedSol (fun _ ↦ w₀) 0 1
      (slMixedEigenvalue (fun _ ↦ w₀) 0 1 n) y := by
    rw [slMixedEigenvalue_const hw₀ n]
    exact isCaratheodorySLMixedSol_const_cos hw₀ n
  obtain ⟨c, hc_eq⟩ := exists_eqOn_const_mul_slMixedNormalizedEigenfun zero_lt_one
    hw_int (fun _ _ ↦ hw₀) hy
  have hint_y : (∫ t in (0 : ℝ)..1, y t ^ 2 * w₀) = 1 := by
    let F : ℝ → ℝ := fun t ↦ t + Real.sin (2 * om * t) / (2 * om)
    have hdF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (y t ^ 2 * w₀) t := fun t _ ↦ by
      have hd_sin : HasDerivAt (fun s ↦ Real.sin (2 * om * s) / (2 * om))
          (Real.cos (2 * om * t)) t := by
        refine (((Real.hasDerivAt_sin (2 * om * t)).comp t
          ((hasDerivAt_id t).const_mul (2 * om))).div_const (2 * om)).congr_deriv ?_
        field_simp [hom.ne']
      refine ((hasDerivAt_id t).add hd_sin).congr_deriv ?_
      dsimp only [y]
      rw [mul_pow, Real.sq_sqrt (by positivity),
        show 2 * om * t = 2 * (om * t) by ring, Real.cos_two_mul]
      field_simp [hw₀.ne']
      ring
    have hcont : Continuous (fun t ↦ y t ^ 2 * w₀) :=
      ((continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).pow 2).mul continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF (hcont.intervalIntegrable 0 1)]
    have hsin1 : Real.sin (2 * om) = 0 := by
      have heq : 2 * om = ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp only [om]; push_cast; ring
      rw [heq]
      exact Real.sin_eq_zero_iff.mpr ⟨(2 * n + 1 : ℤ), by simp⟩
    simp [F, hsin1]
  have hint_H := integral_slMixedNormalizedEigenfun_mul_weight zero_lt_one hw_int (fun _ _ ↦ hw₀)
    n n
  simp only [↓reduceIte] at hint_H
  have hc_sq : c ^ 2 = 1 := by
    have hcongr : (∫ t in (0 : ℝ)..1, y t ^ 2 * w₀) =
        c ^ 2 * ∫ t in (0 : ℝ)..1, slMixedNormalizedEigenfun (fun _ ↦ w₀) 0 1 n t *
          slMixedNormalizedEigenfun (fun _ ↦ w₀) 0 1 n t * w₀ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [hc_eq ht]
      ring
    rw [hint_y, hint_H, mul_one] at hcongr
    exact hcongr.symm
  have hc_pos : 0 < c := by
    have h0 := hc_eq (left_mem_Icc.mpr zero_le_one)
    dsimp only at h0
    have hy0 : 0 < y 0 := by simp only [y, mul_zero, Real.cos_zero, mul_one]; positivity
    have hH0 := slMixedNormalizedEigenfun_left_pos zero_lt_one hw_int (fun _ _ ↦ hw₀) n
    exact pos_of_mul_pos_left (h0 ▸ hy0) hH0.le
  have hc1 : c = 1 := (sq_eq_one_iff.mp hc_sq).resolve_right (by linarith)
  intro t ht
  simpa only [hc1, one_mul] using (hc_eq ht).symm

/-- Homogeneous unit-weight `[0, 1]` eigenvalues `λ_n = 1 / ((n + 1/2) * π)²`. -/
theorem slMixedEigenvalue_const_one (n : ℕ) :
    slMixedEigenvalue (fun _ ↦ 1) 0 1 n = 1 / (((n : ℝ) + 1 / 2) * Real.pi) ^ 2 := by
  simpa using slMixedEigenvalue_const zero_lt_one n

/-- Homogeneous unit-weight `[0, 1]` normalized eigenfunctions
`H_n(t) = √2 * cos(((n + 1/2) * π) * t)` on `[0, 1]`. -/
theorem eqOn_slMixedNormalizedEigenfun_const_one (n : ℕ) :
    EqOn (slMixedNormalizedEigenfun (fun _ ↦ 1) 0 1 n)
      (fun t ↦ Real.sqrt 2 * Real.cos ((((n : ℝ) + 1 / 2) * Real.pi) * t)) (Icc 0 1) := by
  simpa using eqOn_slMixedNormalizedEigenfun_const zero_lt_one n

/-- The unbounded singular integrable Sturm–Liouville weight
`w_sing(t) = 1 / (4 * √t)` for `t > 0` (`0` for `t ≤ 0`) on `[0, 1]`. -/
@[expose] noncomputable def slSingularSqrtWeight (t : ℝ) : ℝ :=
  if 0 < t then 1 / (4 * Real.sqrt t) else 0

/-- Definitional unfolding of `ODE.slSingularSqrtWeight`. -/
theorem slSingularSqrtWeight_def (t : ℝ) :
    slSingularSqrtWeight t = if 0 < t then 1 / (4 * Real.sqrt t) else 0 := rfl

@[simp, grind =]
theorem slSingularSqrtWeight_apply (t : ℝ) :
    slSingularSqrtWeight t = if 0 < t then 1 / (4 * Real.sqrt t) else 0 := rfl

/-- Strict positivity of `ODE.slSingularSqrtWeight` on `(0, 1)`. -/
theorem slSingularSqrtWeight_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < slSingularSqrtWeight t := by
  rw [slSingularSqrtWeight_apply, ite_eq_left ht.1]
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  positivity

/-- Continuity of `ODE.slSingularSqrtWeight` on `(0, 1)`. -/
theorem continuousOn_slSingularSqrtWeight : ContinuousOn slSingularSqrtWeight (Ioo 0 1) := by
  refine (continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
    fun t ht ↦ ?_).congr fun t ht ↦ ite_eq_left ht.1
  exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr ht.1).ne'

/-- `ODE.slSingularSqrtWeight` is unbounded above on `(0, 1)` (genuinely `L¹ \ L^∞`). -/
theorem not_bddAbove_slSingularSqrtWeight : ¬ BddAbove (slSingularSqrtWeight '' Ioo 0 1) := by
  rintro ⟨M, hM⟩
  let B : ℝ := max M 1 + 1
  have hB : 2 ≤ B := by linarith [le_max_right M 1]
  let t : ℝ := 1 / (4 * B) ^ 2
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hval : slSingularSqrtWeight t = B := by
    rw [slSingularSqrtWeight_apply, ite_eq_left ht_pos]
    dsimp only [t]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    field_simp [(by positivity : (4 * B : ℝ) ≠ 0)]
  have hle : B ≤ M := hval ▸ hM ⟨t, ⟨ht_pos, ht_lt⟩, rfl⟩
  linarith [le_max_left M 1]

/-- Integrability `w_sing ∈ L¹([0, 1])` of `ODE.slSingularSqrtWeight`. -/
theorem integrableOn_slSingularSqrtWeight : IntegrableOn slSingularSqrtWeight (Icc 0 1) := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)).const_mul (1 / 4)
  have hioc : IntegrableOn (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  have hcongr : IntegrableOn slSingularSqrtWeight (Ioc 0 1) := by
    refine hioc.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [slSingularSqrtWeight_apply, ite_eq_left ht.1, Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
    ring
  exact hcongr.congr_set_ae Ioc_ae_eq_Icc.symm

/-- Explicit Weyl phase constant `∫_0^1 √(w_sing(t)) dt = 2 / 3`. -/
theorem integral_sqrt_slSingularSqrtWeight :
    (∫ t in (0 : ℝ)..1, Real.sqrt (slSingularSqrtWeight t)) = 2 / 3 := by
  have hcongr : EqOn (fun t : ℝ ↦ Real.sqrt (slSingularSqrtWeight t))
      (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(1 / 4 : ℝ))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [slSingularSqrtWeight_apply, ite_eq_right (lt_irrefl 0), Real.sqrt_zero,
        Real.zero_rpow (by norm_num), mul_zero]
    · have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      rw [slSingularSqrtWeight_apply, ite_eq_left ht_pos, Real.sqrt_eq_iff_eq_sq
        (by positivity) (mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le _))]
      rw [mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le]
      norm_num
      rw [Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow]
      ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- Every normalized eigenfunction for `ODE.slSingularSqrtWeight` is a classical mixed-endpoint
Sturm–Liouville solution on `[0, 1]`. -/
theorem isClassicalSLMixedSol_slSingularSqrtWeight (n : ℕ) :
    IsClassicalSLMixedSol slSingularSqrtWeight 0 1
      (slMixedEigenvalue slSingularSqrtWeight 0 1 n)
      (slMixedNormalizedEigenfun slSingularSqrtWeight 0 1 n) :=
  isClassicalSLMixedSol_slMixedNormalizedEigenfun zero_lt_one integrableOn_slSingularSqrtWeight
    (fun _ ht ↦ slSingularSqrtWeight_pos ht) continuousOn_slSingularSqrtWeight n

/-- Weyl eigenvalue asymptotic `λ_n * (9 / 4) * ((n + 1/2) * π)² → 1` for
`ODE.slSingularSqrtWeight` on `[0, 1]`. -/
theorem tendsto_slMixedEigenvalue_slSingularSqrtWeight :
    Tendsto (fun n : ℕ ↦ slMixedEigenvalue slSingularSqrtWeight 0 1 n * (9 / 4) *
      (((n : ℝ) + 1 / 2) * Real.pi) ^ 2) atTop (𝓝 1) := by
  have hw := tendsto_slMixedEigenvalue_weyl zero_lt_one integrableOn_slSingularSqrtWeight
    fun _ ht ↦ slSingularSqrtWeight_pos ht
  rw [integral_sqrt_slSingularSqrtWeight] at hw
  refine hw.congr fun n ↦ ?_
  have hom : 0 < ((n : ℝ) + 1 / 2) * Real.pi := half_nat_mul_pi_pos n
  generalize ((n : ℝ) + 1 / 2) * Real.pi = om at hom ⊢
  field_simp [hom.ne']
  ring

end ODE
