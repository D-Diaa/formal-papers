module

public import PaperLib.Statistics.CoinBetting.BinaryInverse
public import PaperLib.Statistics.CoinBetting.Potential

import Mathlib.Analysis.Calculus.Monotone

/-!
# Coin-Betting Log-Wealth Potential Sublevel Inverses and Empirical-Variance Bounds

Formalizes the upper and lower sublevel inverses `coinLogPotentialUpperInv`,
`coinLogPotentialLowerInv`, `coinCumLogPotentialUpperInv`, and `coinCumLogPotentialLowerInv` of the
Orabona–Jun coin-betting log-wealth potentials: reflection duality, threshold monotonicity, closed
sublevel sets (lower semicontinuity) and boundary attainment, coordinatewise sample monotonicity,
direct inequality and binary-equality bridges to `InformationTheory.binaryKLUpperInv` and
`InformationTheory.binaryKLLowerInv`, Borel measurability under random `[0, 1]^T`-valued samples,
and empirical-variance Bernstein upper bounds with matching variance-adaptive width lower bounds.

## Main declarations
* `coinLogPotentialUpperInv`, `coinLogPotentialLowerInv`, `coinCumLogPotentialUpperInv`,
  `coinCumLogPotentialLowerInv`, `coinLogPotentialLowerInv_eq_one_sub`,
  `coinLogPotentialUpperInv_symm`, `coinCumLogPotentialLowerInv_eq_one_sub`,
  `coinCumLogPotentialUpperInv_symm`.
* `isClosed_coinLogPotential_sublevel`, `coinLogPotential_upperInv_le`,
  `coinLogPotential_lowerInv_le`, `coinLogPotential_le_iff_mem_Icc`,
  `coinCumLogPotential_le_iff_mem_Icc`, `coinCumLogPotential_upperInv_le`,
  `coinCumLogPotential_lowerInv_le`.
* `coinLogPotentialUpperInv_mono_sample`, `coinLogPotentialLowerInv_mono_sample`,
  `coinCumLogPotentialUpperInv_mono_sample`, `coinCumLogPotentialLowerInv_mono_sample`,
  `coinLogPotentialUpperInv_le_binaryKLUpperInv`, `binaryKLLowerInv_le_coinLogPotentialLowerInv`,
  `coinLogPotentialUpperInv_eq_binaryKLUpperInv_of_binary`,
  `coinLogPotentialLowerInv_eq_binaryKLLowerInv_of_binary`.
* `measurable_coinLogPotentialUpperInv_comp`, `measurable_coinLogPotentialLowerInv_comp`,
  `measurable_coinCumLogPotentialUpperInv_comp`, `measurable_coinCumLogPotentialLowerInv_comp`.
* `abs_sub_sampleMean_le_of_coinLogPotential_le`, `coinCumLogPotentialUpperInv_sub_sampleMean_le`,
  `sampleMean_sub_coinCumLogPotentialLowerInv_le`,
  `coinLogPotential_add_le_of_le_sampleVariance_div`, `le_coinLogPotentialUpperInv_sub_sampleMean`,
  `two_mul_min_le_coinLogPotentialUpperInv_sub_lowerInv`,
  `two_mul_min_le_coinCumLogPotentialUpperInv_sub_lowerInv`,
  `exists_nontrivial_coinLogPotential_witness`.
-/

@[expose] public section

open Set Real MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Sublevel inverses, reflection duality, and threshold monotonicity -/
section SublevelInverses
variable {T : ℕ}

private lemma one_sub_mem_Icc {z : Fin T → ℝ} (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) :
    ∀ t : Fin T, 1 - z t ∈ Icc (0 : ℝ) 1 :=
  fun t ↦ ⟨sub_nonneg.mpr (hz t).2, by linarith [(hz t).1]⟩

private lemma continuousAt_sum {α : Type*} {s : Finset α} {g : α → ℝ → ℝ} {x : ℝ}
    (hg : ∀ i ∈ s, ContinuousAt (g i) x) : ContinuousAt (fun y ↦ ∑ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Upper sublevel inverse $\Psi_+^{-1}(z, C) = \sup\{\mu \in [0, 1] : \Psi(z, \mu) \le C\}$. -/
noncomputable def coinLogPotentialUpperInv (z : Fin T → ℝ) (C : ℝ≥0∞) : ℝ :=
  sSup {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinLogPotential z μ ≤ C}

/-- Lower sublevel inverse $\Psi_-^{-1}(z, C) = \inf\{\mu \in [0, 1] : \Psi(z, \mu) \le C\}$. -/
noncomputable def coinLogPotentialLowerInv (z : Fin T → ℝ) (C : ℝ≥0∞) : ℝ :=
  sInf {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinLogPotential z μ ≤ C}

/-- Cumulative upper sublevel inverse $\psi_{T,+}^{-1}(z, C)$. -/
noncomputable def coinCumLogPotentialUpperInv (z : Fin T → ℝ) (C : ℝ≥0∞) : ℝ :=
  sSup {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinCumLogPotential z μ ≤ C}

/-- Cumulative lower sublevel inverse $\psi_{T,-}^{-1}(z, C)$. -/
noncomputable def coinCumLogPotentialLowerInv (z : Fin T → ℝ) (C : ℝ≥0∞) : ℝ :=
  sInf {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinCumLogPotential z μ ≤ C}

lemma coinLogPotentialUpperInv_def (z : Fin T → ℝ) (C : ℝ≥0∞) : coinLogPotentialUpperInv z C =
    sSup {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinLogPotential z μ ≤ C} := rfl

lemma coinLogPotentialLowerInv_def (z : Fin T → ℝ) (C : ℝ≥0∞) : coinLogPotentialLowerInv z C =
    sInf {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinLogPotential z μ ≤ C} := rfl

lemma coinCumLogPotentialUpperInv_def (z : Fin T → ℝ) (C : ℝ≥0∞) : coinCumLogPotentialUpperInv z C =
    sSup {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinCumLogPotential z μ ≤ C} := rfl

lemma coinCumLogPotentialLowerInv_def (z : Fin T → ℝ) (C : ℝ≥0∞) : coinCumLogPotentialLowerInv z C =
    sInf {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinCumLogPotential z μ ≤ C} := rfl

lemma coinCumLogPotentialUpperInv_eq_div (hT : 1 ≤ T) (z : Fin T → ℝ) (C : ℝ≥0∞) :
    coinCumLogPotentialUpperInv z C = coinLogPotentialUpperInv z (C / (T : ℝ≥0∞)) := by
  simp only [coinCumLogPotentialUpperInv_def, coinLogPotentialUpperInv_def,
    coinCumLogPotential_le_iff hT]

lemma coinCumLogPotentialLowerInv_eq_div (hT : 1 ≤ T) (z : Fin T → ℝ) (C : ℝ≥0∞) :
    coinCumLogPotentialLowerInv z C = coinLogPotentialLowerInv z (C / (T : ℝ≥0∞)) := by
  simp only [coinCumLogPotentialLowerInv_def, coinLogPotentialLowerInv_def,
    coinCumLogPotential_le_iff hT]

private lemma sublevel_nonempty (hT : 1 ≤ T) {z : Fin T → ℝ}
    (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) (C : ℝ≥0∞) :
    {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinLogPotential z μ ≤ C}.Nonempty :=
  ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz,
    (coinLogPotential_sampleMean hT hz).le.trans bot_le⟩

private lemma sublevel_bddAbove (z : Fin T → ℝ) (C : ℝ≥0∞) :
    BddAbove {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinLogPotential z μ ≤ C} := ⟨1, fun _ h ↦ h.1.2⟩

private lemma sublevel_bddBelow (z : Fin T → ℝ) (C : ℝ≥0∞) :
    BddBelow {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinLogPotential z μ ≤ C} := ⟨0, fun _ h ↦ h.1.1⟩

private lemma cumSublevel_bddAbove (z : Fin T → ℝ) (C : ℝ≥0∞) :
    BddAbove {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinCumLogPotential z μ ≤ C} := ⟨1, fun _ h ↦ h.1.2⟩

private lemma cumSublevel_bddBelow (z : Fin T → ℝ) (C : ℝ≥0∞) :
    BddBelow {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinCumLogPotential z μ ≤ C} := ⟨0, fun _ h ↦ h.1.1⟩

@[simp, grind =] lemma coinLogPotentialUpperInv_top (z : Fin T → ℝ) :
    coinLogPotentialUpperInv z ⊤ = 1 :=
  le_antisymm (csSup_le ⟨1, by simp⟩ fun _ h ↦ h.1.2)
    (le_csSup (sublevel_bddAbove z ⊤) ⟨by simp, le_top⟩)

@[simp, grind =] lemma coinLogPotentialLowerInv_top (z : Fin T → ℝ) :
    coinLogPotentialLowerInv z ⊤ = 0 :=
  le_antisymm (csInf_le (sublevel_bddBelow z ⊤) ⟨by simp, le_top⟩)
    (le_csInf ⟨0, by simp⟩ fun _ h ↦ h.1.1)

@[simp, grind =] lemma coinCumLogPotentialUpperInv_top (z : Fin T → ℝ) :
    coinCumLogPotentialUpperInv z ⊤ = 1 :=
  le_antisymm (csSup_le ⟨1, by simp⟩ fun _ h ↦ h.1.2)
    (le_csSup (cumSublevel_bddAbove z ⊤) ⟨by simp, le_top⟩)

@[simp, grind =] lemma coinCumLogPotentialLowerInv_top (z : Fin T → ℝ) :
    coinCumLogPotentialLowerInv z ⊤ = 0 :=
  le_antisymm (csInf_le (cumSublevel_bddBelow z ⊤) ⟨by simp, le_top⟩)
    (le_csInf ⟨0, by simp⟩ fun _ h ↦ h.1.1)

lemma coinLogPotentialUpperInv_fin_zero (z : Fin 0 → ℝ) (C : ℝ≥0∞) :
    coinLogPotentialUpperInv z C = 1 := by
  have h1 : (1 : ℝ) ∈ {μ : ℝ | μ ∈ Icc 0 1 ∧ coinLogPotential z μ ≤ C} :=
    ⟨⟨zero_le_one, le_rfl⟩, (coinLogPotential_fin_zero z ⟨zero_le_one, le_rfl⟩).le.trans bot_le⟩
  exact le_antisymm (csSup_le ⟨1, h1⟩ fun _ h ↦ h.1.2) (le_csSup (sublevel_bddAbove z C) h1)

lemma coinLogPotentialLowerInv_fin_zero (z : Fin 0 → ℝ) (C : ℝ≥0∞) :
    coinLogPotentialLowerInv z C = 0 := by
  have h0 : (0 : ℝ) ∈ {μ : ℝ | μ ∈ Icc 0 1 ∧ coinLogPotential z μ ≤ C} :=
    ⟨⟨le_rfl, zero_le_one⟩, (coinLogPotential_fin_zero z ⟨le_rfl, zero_le_one⟩).le.trans bot_le⟩
  exact le_antisymm (csInf_le (sublevel_bddBelow z C) h0) (le_csInf ⟨0, h0⟩ fun _ h ↦ h.1.1)

lemma coinCumLogPotentialUpperInv_fin_zero (z : Fin 0 → ℝ) (C : ℝ≥0∞) :
    coinCumLogPotentialUpperInv z C = 1 :=
  le_antisymm (csSup_le ⟨1, by simp⟩ fun _ h ↦ h.1.2)
    (le_csSup (cumSublevel_bddAbove z C) (by simp))

lemma coinCumLogPotentialLowerInv_fin_zero (z : Fin 0 → ℝ) (C : ℝ≥0∞) :
    coinCumLogPotentialLowerInv z C = 0 :=
  le_antisymm (csInf_le (cumSublevel_bddBelow z C) (by simp))
    (le_csInf ⟨0, by simp⟩ fun _ h ↦ h.1.1)

lemma mem_Icc_coinLogPotentialInv_of_le {z : Fin T → ℝ} {C : ℝ≥0∞} {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) (hle : coinLogPotential z μ ≤ C) :
    μ ∈ Icc (coinLogPotentialLowerInv z C) (coinLogPotentialUpperInv z C) :=
  ⟨csInf_le (sublevel_bddBelow z C) ⟨hμ, hle⟩, le_csSup (sublevel_bddAbove z C) ⟨hμ, hle⟩⟩

lemma mem_Icc_coinCumLogPotentialInv_of_le (hT : 1 ≤ T) {z : Fin T → ℝ} {C : ℝ≥0∞} {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) (hle : coinCumLogPotential z μ ≤ C) :
    μ ∈ Icc (coinCumLogPotentialLowerInv z C) (coinCumLogPotentialUpperInv z C) := by
  rw [coinCumLogPotentialLowerInv_eq_div hT, coinCumLogPotentialUpperInv_eq_div hT]
  exact mem_Icc_coinLogPotentialInv_of_le hμ ((coinCumLogPotential_le_iff hT z μ C).mp hle)

/-! ### Bounded-sample properties, lower semicontinuity, and attainment -/
section BoundedInv
variable (hT : 1 ≤ T) {z : Fin T → ℝ} (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1)
include hT hz

lemma sampleMean_le_coinLogPotentialUpperInv (C : ℝ≥0∞) :
    sampleMean z ≤ coinLogPotentialUpperInv z C :=
  le_csSup (sublevel_bddAbove z C) ⟨sampleMean_mem_Icc_zero_one hz,
    (coinLogPotential_sampleMean hT hz).le.trans bot_le⟩

lemma coinLogPotentialLowerInv_le_sampleMean (C : ℝ≥0∞) :
    coinLogPotentialLowerInv z C ≤ sampleMean z :=
  csInf_le (sublevel_bddBelow z C) ⟨sampleMean_mem_Icc_zero_one hz,
    (coinLogPotential_sampleMean hT hz).le.trans bot_le⟩

lemma coinLogPotentialLowerInv_le_coinLogPotentialUpperInv (C : ℝ≥0∞) :
    coinLogPotentialLowerInv z C ≤ coinLogPotentialUpperInv z C :=
  (coinLogPotentialLowerInv_le_sampleMean hT hz C).trans
    (sampleMean_le_coinLogPotentialUpperInv hT hz C)

lemma coinLogPotentialUpperInv_mem_Icc (C : ℝ≥0∞) :
    coinLogPotentialUpperInv z C ∈ Icc (0 : ℝ) 1 :=
  ⟨(sampleMean_mem_Icc_zero_one hz).1.trans (sampleMean_le_coinLogPotentialUpperInv hT hz C),
    csSup_le (sublevel_nonempty hT hz C) fun _ h ↦ h.1.2⟩

lemma coinLogPotentialLowerInv_mem_Icc (C : ℝ≥0∞) :
    coinLogPotentialLowerInv z C ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csInf (sublevel_nonempty hT hz C) fun _ h ↦ h.1.1,
    (coinLogPotentialLowerInv_le_sampleMean hT hz C).trans (sampleMean_mem_Icc_zero_one hz).2⟩

/-- Reflection duality between lower and upper sublevel inverses. -/
theorem coinLogPotentialLowerInv_eq_one_sub (C : ℝ≥0∞) :
    coinLogPotentialLowerInv z C = 1 - coinLogPotentialUpperInv (fun t ↦ 1 - z t) C := by
  refine le_antisymm ?_ (le_csInf (sublevel_nonempty hT hz C) fun μ hμ ↦ by
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
    exact le_csSup (sublevel_bddAbove _ C)
      ⟨⟨sub_nonneg.mpr hμ.1.2, by linarith [hμ.1.1]⟩, by rw [coinLogPotential_symm]; exact hμ.2⟩)
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  refine csSup_le (sublevel_nonempty hT (one_sub_mem_Icc hz) C) fun ν hν ↦ ?_
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  exact csInf_le (sublevel_bddBelow z C) ⟨⟨sub_nonneg.mpr hν.1.2, by linarith [hν.1.1]⟩, by
    rw [← coinLogPotential_symm z (1 - ν), sub_sub_cancel]; exact hν.2⟩

/-- Reflection duality for `coinLogPotentialUpperInv` under `z ↦ 1 - z`. -/
theorem coinLogPotentialUpperInv_symm (C : ℝ≥0∞) :
    coinLogPotentialUpperInv (fun t ↦ 1 - z t) C = 1 - coinLogPotentialLowerInv z C := by
  linarith [coinLogPotentialLowerInv_eq_one_sub hT hz C]

/-- Monotonicity of `coinLogPotentialUpperInv` in the threshold `C`. -/
theorem coinLogPotentialUpperInv_mono_threshold {C₁ C₂ : ℝ≥0∞} (hC : C₁ ≤ C₂) :
    coinLogPotentialUpperInv z C₁ ≤ coinLogPotentialUpperInv z C₂ :=
  csSup_le (sublevel_nonempty hT hz C₁) fun _ h ↦
    le_csSup (sublevel_bddAbove z C₂) ⟨h.1, h.2.trans hC⟩

/-- Antitonicity of `coinLogPotentialLowerInv` in the threshold `C`. -/
theorem coinLogPotentialLowerInv_anti_threshold {C₁ C₂ : ℝ≥0∞} (hC : C₁ ≤ C₂) :
    coinLogPotentialLowerInv z C₂ ≤ coinLogPotentialLowerInv z C₁ := by
  rw [coinLogPotentialLowerInv_eq_one_sub hT hz C₂, coinLogPotentialLowerInv_eq_one_sub hT hz C₁]
  exact sub_le_sub_left (coinLogPotentialUpperInv_mono_threshold hT (one_sub_mem_Icc hz) hC) 1

lemma coinLogPotentialUpperInv_zero : coinLogPotentialUpperInv z 0 = sampleMean z :=
  le_antisymm (csSup_le (sublevel_nonempty hT hz 0) fun _ h ↦
    ((coinLogPotential_eq_zero_iff hT hz h.1).mp (le_zero_iff.mp h.2)).le)
    (sampleMean_le_coinLogPotentialUpperInv hT hz 0)

lemma coinLogPotentialLowerInv_zero : coinLogPotentialLowerInv z 0 = sampleMean z := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  rw [coinLogPotentialLowerInv_eq_one_sub hT hz 0,
    coinLogPotentialUpperInv_zero hT (one_sub_mem_Icc hz), sampleMean_one_sub]; ring

lemma sampleMean_le_coinCumLogPotentialUpperInv (C : ℝ≥0∞) :
    sampleMean z ≤ coinCumLogPotentialUpperInv z C :=
  (coinCumLogPotentialUpperInv_eq_div hT z C) ▸ sampleMean_le_coinLogPotentialUpperInv hT hz _

lemma coinCumLogPotentialLowerInv_le_sampleMean (C : ℝ≥0∞) :
    coinCumLogPotentialLowerInv z C ≤ sampleMean z :=
  (coinCumLogPotentialLowerInv_eq_div hT z C) ▸ coinLogPotentialLowerInv_le_sampleMean hT hz _

lemma coinCumLogPotentialLowerInv_le_coinCumLogPotentialUpperInv (C : ℝ≥0∞) :
    coinCumLogPotentialLowerInv z C ≤ coinCumLogPotentialUpperInv z C :=
  (coinCumLogPotentialLowerInv_le_sampleMean hT hz C).trans
    (sampleMean_le_coinCumLogPotentialUpperInv hT hz C)

lemma coinCumLogPotentialUpperInv_mem_Icc (C : ℝ≥0∞) :
    coinCumLogPotentialUpperInv z C ∈ Icc (0 : ℝ) 1 :=
  (coinCumLogPotentialUpperInv_eq_div hT z C) ▸ coinLogPotentialUpperInv_mem_Icc hT hz _

lemma coinCumLogPotentialLowerInv_mem_Icc (C : ℝ≥0∞) :
    coinCumLogPotentialLowerInv z C ∈ Icc (0 : ℝ) 1 :=
  (coinCumLogPotentialLowerInv_eq_div hT z C) ▸ coinLogPotentialLowerInv_mem_Icc hT hz _

/-- Reflection duality between cumulative lower and upper sublevel inverses. -/
theorem coinCumLogPotentialLowerInv_eq_one_sub (C : ℝ≥0∞) :
    coinCumLogPotentialLowerInv z C = 1 - coinCumLogPotentialUpperInv (fun t ↦ 1 - z t) C := by
  rw [coinCumLogPotentialLowerInv_eq_div hT, coinCumLogPotentialUpperInv_eq_div hT]
  exact coinLogPotentialLowerInv_eq_one_sub hT hz _

/-- Reflection duality for `coinCumLogPotentialUpperInv` under `z ↦ 1 - z`. -/
theorem coinCumLogPotentialUpperInv_symm (C : ℝ≥0∞) :
    coinCumLogPotentialUpperInv (fun t ↦ 1 - z t) C = 1 - coinCumLogPotentialLowerInv z C := by
  linarith [coinCumLogPotentialLowerInv_eq_one_sub hT hz C]

/-- Monotonicity of `coinCumLogPotentialUpperInv` in the threshold `C`. -/
theorem coinCumLogPotentialUpperInv_mono_threshold {C₁ C₂ : ℝ≥0∞} (hC : C₁ ≤ C₂) :
    coinCumLogPotentialUpperInv z C₁ ≤ coinCumLogPotentialUpperInv z C₂ := by
  rw [coinCumLogPotentialUpperInv_eq_div hT, coinCumLogPotentialUpperInv_eq_div hT]
  exact coinLogPotentialUpperInv_mono_threshold hT hz (ENNReal.div_le_div_right hC _)

/-- Antitonicity of `coinCumLogPotentialLowerInv` in the threshold `C`. -/
theorem coinCumLogPotentialLowerInv_anti_threshold {C₁ C₂ : ℝ≥0∞} (hC : C₁ ≤ C₂) :
    coinCumLogPotentialLowerInv z C₂ ≤ coinCumLogPotentialLowerInv z C₁ := by
  rw [coinCumLogPotentialLowerInv_eq_div hT, coinCumLogPotentialLowerInv_eq_div hT]
  exact coinLogPotentialLowerInv_anti_threshold hT hz (ENNReal.div_le_div_right hC _)

lemma coinCumLogPotentialUpperInv_zero : coinCumLogPotentialUpperInv z 0 = sampleMean z := by
  rw [coinCumLogPotentialUpperInv_eq_div hT, ENNReal.zero_div]
  exact coinLogPotentialUpperInv_zero hT hz

lemma coinCumLogPotentialLowerInv_zero : coinCumLogPotentialLowerInv z 0 = sampleMean z := by
  rw [coinCumLogPotentialLowerInv_eq_div hT, ENNReal.zero_div]
  exact coinLogPotentialLowerInv_zero hT hz

private lemma forall_eq_zero_of_tendsto_zero {C : ℝ≥0∞} (hCt : C ≠ ⊤) {u : ℕ → ℝ}
    (hu_mem : ∀ n, u n ∈ Icc (0 : ℝ) 1) (hu_le : ∀ n, coinLogPotential z (u n) ≤ C)
    (hlim : Filter.Tendsto u Filter.atTop (nhds 0)) : ∀ t : Fin T, z t = 0 := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  rw [← sampleMean_eq_zero_iff fun t ↦ (hz t).1]; by_contra hpne
  have hm := sampleMean_mem_Icc_zero_one hz; set p := sampleMean z
  have hp0 : 0 < p := lt_of_le_of_ne hm.1 (Ne.symm hpne)
  set K := Real.exp ((C.toReal + 2) / p)
  rcases (Metric.tendsto_atTop.mp hlim) (min (1 / 2) (p / K)) (by positivity) with ⟨N, hN⟩
  have hdist := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_mem N).1] at hdist
  have hu1 : u N < 1 := lt_of_lt_of_le (hdist.trans_le (min_le_left _ _)) (by norm_num)
  rcases (hu_mem N).1.eq_or_lt with hu0 | hu0
  · refine hCt (top_unique ?_); have h := hu_le N; rw [← hu0, coinLogPotential_zero] at h
    simpa [show ¬∀ t : Fin T, z t = 0 from fun hf ↦
      hpne ((sampleMean_eq_zero_iff fun t ↦ (hz t).1).mpr hf)] using h
  have hkl := (binaryKL_sampleMean_le_coinLogPotential hT hz ⟨u N, hu_mem N⟩).trans (hu_le N)
  rw [binaryKL_of_pos_of_lt_one ⟨p, hm⟩ hu0 hu1, ENNReal.ofReal_le_iff_le_toReal hCt] at hkl
  have hrem : -1 ≤ (1 - p) * Real.log ((1 - p) / (1 - u N)) := by
    rcases hm.2.eq_or_lt with hp1 | hp1; · simp [hp1]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hu1) (sub_pos.mpr hp1))
    have hlog_inv : Real.log ((1 - u N) / (1 - p)) = -Real.log ((1 - p) / (1 - u N)) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv] at h1
    nlinarith [mul_le_mul_of_nonneg_left (by linarith :
      1 - (1 - u N) / (1 - p) ≤ Real.log ((1 - p) / (1 - u N))) (sub_nonneg.mpr hm.2),
      show (1 - p) * (1 - (1 - u N) / (1 - p)) = u N - p by
        field_simp [(sub_pos.mpr hp1).ne']; ring]
  have hlog := Real.log_lt_log (Real.exp_pos _) ((lt_div_iff₀ hu0).mpr <|
    mul_comm K (u N) ▸ (lt_div_iff₀ (Real.exp_pos _)).mp (hdist.trans_le (min_le_right _ _)))
  rw [Real.log_exp, div_lt_iff₀ hp0] at hlog; dsimp only at hkl
  linarith [mul_comm (Real.log (p / u N)) p]

/-- Closedness of sublevel sets of `coinLogPotential z` on `[0, 1]` (lower semicontinuity). -/
theorem isClosed_coinLogPotential_sublevel (C : ℝ≥0∞) :
    IsClosed {μ : ℝ | μ ∈ Icc (0 : ℝ) 1 ∧ coinLogPotential z μ ≤ C} := by
  refine isSeqClosed_iff_isClosed.mp fun u μ hu hlim ↦ ?_
  have hμ_Icc : μ ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ (hu n).1)
  refine ⟨hμ_Icc, ?_⟩; by_cases hCt : C = ⊤; · simp [hCt]
  rcases hμ_Icc.1.eq_or_lt with rfl | hμ0
  · simp [forall_eq_zero_of_tendsto_zero hT hz hCt (fun n ↦ (hu n).1) (fun n ↦ (hu n).2) hlim]
  rcases hμ_Icc.2.eq_or_lt with rfl | hμ1
  · rw [← coinLogPotential_symm z 1, sub_self]
    simp [forall_eq_zero_of_tendsto_zero hT (one_sub_mem_Icc hz) hCt
      (fun n ↦ ⟨sub_nonneg.mpr (hu n).1.2, by linarith [(hu n).1.1]⟩)
      (fun n ↦ by rw [coinLogPotential_symm]; exact (hu n).2)
      (by simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim)]
  rw [coinLogPotential_eq_iSup_rat_Ioo z ⟨hμ0, hμ1⟩]; refine iSup_le fun q ↦ ?_
  split_ifs with hq; swap; · exact bot_le
  by_cases hpos : ∀ t : Fin T, 0 < 1 + (q : ℝ) * (z t - μ)
  swap; · rw [coinBettingObj_of_not_pos hpos]; exact bot_le
  have hev_l : ∀ᶠ n in Filter.atTop, -(1 - u n)⁻¹ < (q : ℝ) :=
    (((continuousAt_const.sub continuousAt_id).inv₀ (sub_pos.mpr hμ1).ne').neg.tendsto.comp
      hlim).eventually (isOpen_Iio.mem_nhds hq.1)
  have hev_r : ∀ᶠ n in Filter.atTop, (q : ℝ) < (u n)⁻¹ :=
    ((continuousAt_id.inv₀ hμ0.ne').tendsto.comp hlim).eventually (isOpen_Ioi.mem_nhds hq.2)
  have hev_pos : ∀ᶠ n in Filter.atTop, ∀ t : Fin T, 0 < 1 + (q : ℝ) * (z t - u n) :=
    Filter.eventually_all.mpr fun t ↦
      ((by fun_prop : ContinuousAt (fun x : ℝ ↦ 1 + (q : ℝ) * (z t - x)) μ).tendsto.comp
        hlim).eventually (isOpen_Ioi.mem_nhds (hpos t))
  have hcont : ContinuousAt
      (fun x : ℝ ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, Real.log (1 + (q : ℝ) * (z t - x))) μ :=
    continuousAt_const.mul <| continuousAt_sum (g := fun t x ↦ Real.log (1 + (q : ℝ) * (z t - x)))
      fun t _ ↦ ContinuousAt.log (by fun_prop) (hpos t).ne'
  rw [coinBettingObj_of_pos hpos]
  refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hcont.tendsto.comp hlim)) ?_
  filter_upwards [hlim.eventually (isOpen_Ioo.mem_nhds ⟨hμ0, hμ1⟩), hev_l, hev_r, hev_pos] with
    n hIoo hl hr hp
  dsimp only [Function.comp_apply]; rw [← coinBettingObj_of_pos hp]
  exact (coinBettingObj_le_coinLogPotential z hIoo ⟨hl.le, hr.le⟩).trans (hu n).2

/-- Attainment at the upper sublevel inverse. -/
theorem coinLogPotential_upperInv_le (C : ℝ≥0∞) :
    coinLogPotential z (coinLogPotentialUpperInv z C) ≤ C :=
  ((isClosed_coinLogPotential_sublevel hT hz C).csSup_mem
    (sublevel_nonempty hT hz C) (sublevel_bddAbove z C)).2

/-- Attainment at the lower sublevel inverse. -/
theorem coinLogPotential_lowerInv_le (C : ℝ≥0∞) :
    coinLogPotential z (coinLogPotentialLowerInv z C) ≤ C :=
  ((isClosed_coinLogPotential_sublevel hT hz C).csInf_mem
    (sublevel_nonempty hT hz C) (sublevel_bddBelow z C)).2

/-- Interval characterization of sublevel sets of `coinLogPotential`. -/
theorem coinLogPotential_le_iff_mem_Icc (C : ℝ≥0∞) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    coinLogPotential z μ ≤ C ↔
      μ ∈ Icc (coinLogPotentialLowerInv z C) (coinLogPotentialUpperInv z C) := by
  refine ⟨mem_Icc_coinLogPotentialInv_of_le hμ, fun hmem ↦ ?_⟩
  rcases le_total μ (sampleMean z) with hle | hge
  · exact (antitoneOn_coinLogPotential_zero_Icc hT hz
      ⟨(coinLogPotentialLowerInv_mem_Icc hT hz C).1,
        coinLogPotentialLowerInv_le_sampleMean hT hz C⟩
      ⟨hμ.1, hle⟩ hmem.1).trans (coinLogPotential_lowerInv_le hT hz C)
  · exact (monotoneOn_coinLogPotential_Icc_one hT hz ⟨hge, hμ.2⟩
      ⟨sampleMean_le_coinLogPotentialUpperInv hT hz C,
        (coinLogPotentialUpperInv_mem_Icc hT hz C).2⟩ hmem.2).trans
      (coinLogPotential_upperInv_le hT hz C)

/-- Interval characterization of sublevel sets of `coinCumLogPotential`. -/
theorem coinCumLogPotential_le_iff_mem_Icc (C : ℝ≥0∞) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    coinCumLogPotential z μ ≤ C ↔
      μ ∈ Icc (coinCumLogPotentialLowerInv z C) (coinCumLogPotentialUpperInv z C) := by
  rw [coinCumLogPotential_le_iff hT, coinCumLogPotentialLowerInv_eq_div hT,
    coinCumLogPotentialUpperInv_eq_div hT]
  exact coinLogPotential_le_iff_mem_Icc hT hz (C / (T : ℝ≥0∞)) hμ

/-- Attainment at the cumulative upper sublevel inverse. -/
theorem coinCumLogPotential_upperInv_le (C : ℝ≥0∞) :
    coinCumLogPotential z (coinCumLogPotentialUpperInv z C) ≤ C := by
  rw [coinCumLogPotential_le_iff hT, coinCumLogPotentialUpperInv_eq_div hT]
  exact coinLogPotential_upperInv_le hT hz (C / (T : ℝ≥0∞))

/-- Attainment at the cumulative lower sublevel inverse. -/
theorem coinCumLogPotential_lowerInv_le (C : ℝ≥0∞) :
    coinCumLogPotential z (coinCumLogPotentialLowerInv z C) ≤ C := by
  rw [coinCumLogPotential_le_iff hT, coinCumLogPotentialLowerInv_eq_div hT]
  exact coinLogPotential_lowerInv_le hT hz (C / (T : ℝ≥0∞))

lemma lt_coinLogPotentialUpperInv_iff (C : ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) :
    a < coinLogPotentialUpperInv z C ↔
      a < sampleMean z ∨ ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ coinLogPotential z q ≤ C := by
  refine ⟨fun hlt ↦ ?_, fun h ↦ h.elim
    (fun hm ↦ hm.trans_le (sampleMean_le_coinLogPotentialUpperInv hT hz C))
    (fun ⟨q, hql, hq1, hle⟩ ↦ hql.trans_le
      (le_csSup (sublevel_bddAbove z C) ⟨⟨ha.trans hql.le, hq1⟩, hle⟩))⟩
  rcases lt_or_ge a (sampleMean z) with hm | hm; · exact Or.inl hm
  right; rcases exists_rat_btwn hlt with ⟨q, hql, hqr⟩
  have hq1 : (q : ℝ) ≤ 1 := hqr.le.trans (coinLogPotentialUpperInv_mem_Icc hT hz C).2
  exact ⟨q, hql, hq1, (coinLogPotential_le_iff_mem_Icc hT hz C ⟨ha.trans hql.le, hq1⟩).mpr
    ⟨(coinLogPotentialLowerInv_le_sampleMean hT hz C).trans (hm.trans hql.le), hqr.le⟩⟩
end BoundedInv

/-! ### Coordinatewise sample monotonicity of sublevel inverses -/
section SampleMonoInv
variable (hT : 1 ≤ T) {z z' : Fin T → ℝ}
  (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) (hz' : ∀ t, z' t ∈ Icc (0 : ℝ) 1) (hzz' : z' ≤ z)
include hT hz hz' hzz'

/-- Coordinatewise sample monotonicity of `coinLogPotentialUpperInv`. -/
theorem coinLogPotentialUpperInv_mono_sample (C : ℝ≥0∞) :
    coinLogPotentialUpperInv z' C ≤ coinLogPotentialUpperInv z C :=
  csSup_le (sublevel_nonempty hT hz' C) fun μ hμ ↦ (le_or_gt μ (sampleMean z)).elim
    (fun hle ↦ hle.trans (sampleMean_le_coinLogPotentialUpperInv hT hz C))
    (fun hgt ↦ le_csSup (sublevel_bddAbove z C)
      ⟨hμ.1, (coinLogPotential_le_of_le_of_sampleMean_le hT hz hzz' hμ.1 hgt.le).trans hμ.2⟩)

/-- Coordinatewise sample monotonicity of `coinLogPotentialLowerInv`. -/
theorem coinLogPotentialLowerInv_mono_sample (C : ℝ≥0∞) :
    coinLogPotentialLowerInv z' C ≤ coinLogPotentialLowerInv z C := by
  rw [coinLogPotentialLowerInv_eq_one_sub hT hz' C, coinLogPotentialLowerInv_eq_one_sub hT hz C]
  exact sub_le_sub_left (coinLogPotentialUpperInv_mono_sample hT (one_sub_mem_Icc hz')
    (one_sub_mem_Icc hz) (fun t ↦ sub_le_sub_left (hzz' t) 1) C) 1

/-- Coordinatewise sample monotonicity of `coinCumLogPotentialUpperInv`. -/
theorem coinCumLogPotentialUpperInv_mono_sample (C : ℝ≥0∞) :
    coinCumLogPotentialUpperInv z' C ≤ coinCumLogPotentialUpperInv z C := by
  rw [coinCumLogPotentialUpperInv_eq_div hT, coinCumLogPotentialUpperInv_eq_div hT]
  exact coinLogPotentialUpperInv_mono_sample hT hz hz' hzz' (C / (T : ℝ≥0∞))

/-- Coordinatewise sample monotonicity of `coinCumLogPotentialLowerInv`. -/
theorem coinCumLogPotentialLowerInv_mono_sample (C : ℝ≥0∞) :
    coinCumLogPotentialLowerInv z' C ≤ coinCumLogPotentialLowerInv z C := by
  rw [coinCumLogPotentialLowerInv_eq_div hT, coinCumLogPotentialLowerInv_eq_div hT]
  exact coinLogPotentialLowerInv_mono_sample hT hz hz' hzz' (C / (T : ℝ≥0∞))
end SampleMonoInv

/-! ### Direct bridges to `InformationTheory.binaryKLUpperInv` and `binaryKLLowerInv` -/
section BinaryInverseBridge
variable (hT : 1 ≤ T)
include hT

/-- `coinLogPotentialUpperInv z C` never exceeds `binaryKLUpperInv` at `sampleMean z`. -/
theorem coinLogPotentialUpperInv_le_binaryKLUpperInv {z : Fin T → ℝ}
    (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) (C : ℝ≥0∞) :
    coinLogPotentialUpperInv z C ≤
      binaryKLUpperInv ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩ C := by
  let u : unitInterval := ⟨coinLogPotentialUpperInv z C, coinLogPotentialUpperInv_mem_Icc hT hz C⟩
  exact ((binaryKL_le_iff_mem_Icc ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩ u C).mp
    ((binaryKL_sampleMean_le_coinLogPotential hT hz u).trans
      (coinLogPotential_upperInv_le hT hz C))).2

/-- `coinLogPotentialLowerInv z C` is at least `binaryKLLowerInv` at `sampleMean z`. -/
theorem binaryKLLowerInv_le_coinLogPotentialLowerInv {z : Fin T → ℝ}
    (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) (C : ℝ≥0∞) :
    binaryKLLowerInv ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩ C ≤
      coinLogPotentialLowerInv z C := by
  let l : unitInterval := ⟨coinLogPotentialLowerInv z C, coinLogPotentialLowerInv_mem_Icc hT hz C⟩
  exact ((binaryKL_le_iff_mem_Icc ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩ l C).mp
    ((binaryKL_sampleMean_le_coinLogPotential hT hz l).trans
      (coinLogPotential_lowerInv_le hT hz C))).1

/-- Cumulative upper-inverse comparison against `binaryKLUpperInv` at threshold `C / T`. -/
theorem coinCumLogPotentialUpperInv_le_binaryKLUpperInv {z : Fin T → ℝ}
    (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) (C : ℝ≥0∞) :
    coinCumLogPotentialUpperInv z C ≤
      binaryKLUpperInv ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩ (C / (T : ℝ≥0∞)) := by
  rw [coinCumLogPotentialUpperInv_eq_div hT]
  exact coinLogPotentialUpperInv_le_binaryKLUpperInv hT hz (C / (T : ℝ≥0∞))

/-- Cumulative lower-inverse comparison against `binaryKLLowerInv` at threshold `C / T`. -/
theorem binaryKLLowerInv_le_coinCumLogPotentialLowerInv {z : Fin T → ℝ}
    (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) (C : ℝ≥0∞) :
    binaryKLLowerInv ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩ (C / (T : ℝ≥0∞)) ≤
      coinCumLogPotentialLowerInv z C := by
  rw [coinCumLogPotentialLowerInv_eq_div hT]
  exact binaryKLLowerInv_le_coinLogPotentialLowerInv hT hz (C / (T : ℝ≥0∞))

/-- For `{0, 1}`-valued samples, `coinLogPotentialUpperInv` equals `binaryKLUpperInv`. -/
theorem coinLogPotentialUpperInv_eq_binaryKLUpperInv_of_binary {z : Fin T → ℝ}
    (hbin : ∀ t : Fin T, z t = 0 ∨ z t = 1) (C : ℝ≥0∞) :
    coinLogPotentialUpperInv z C =
      binaryKLUpperInv ⟨sampleMean z, sampleMean_mem_Icc_of_binary hbin⟩ C := by
  have hz : ∀ t : Fin T, z t ∈ Icc (0 : ℝ) 1 := fun t ↦ by rcases hbin t with h | h <;> simp [h]
  let p : unitInterval := ⟨sampleMean z, sampleMean_mem_Icc_of_binary hbin⟩
  let u : unitInterval := ⟨binaryKLUpperInv p C, binaryKLUpperInv_mem_Icc p C⟩
  refine le_antisymm (coinLogPotentialUpperInv_le_binaryKLUpperInv hT hz C) ?_
  have hpot : coinLogPotential z u ≤ C := by
    rw [coinLogPotential_eq_binaryKL_of_binary hT hbin u]; exact binaryKL_binaryKLUpperInv_le p C
  exact ((coinLogPotential_le_iff_mem_Icc hT hz C u.2).mp hpot).2

/-- For `{0, 1}`-valued samples, `coinLogPotentialLowerInv` equals `binaryKLLowerInv`. -/
theorem coinLogPotentialLowerInv_eq_binaryKLLowerInv_of_binary {z : Fin T → ℝ}
    (hbin : ∀ t : Fin T, z t = 0 ∨ z t = 1) (C : ℝ≥0∞) :
    coinLogPotentialLowerInv z C =
      binaryKLLowerInv ⟨sampleMean z, sampleMean_mem_Icc_of_binary hbin⟩ C := by
  have hz : ∀ t : Fin T, z t ∈ Icc (0 : ℝ) 1 := fun t ↦ by rcases hbin t with h | h <;> simp [h]
  let p : unitInterval := ⟨sampleMean z, sampleMean_mem_Icc_of_binary hbin⟩
  let l : unitInterval := ⟨binaryKLLowerInv p C, binaryKLLowerInv_mem_Icc p C⟩
  refine le_antisymm ?_ (binaryKLLowerInv_le_coinLogPotentialLowerInv hT hz C)
  have hpot : coinLogPotential z l ≤ C := by
    rw [coinLogPotential_eq_binaryKL_of_binary hT hbin l]; exact binaryKL_binaryKLLowerInv_le p C
  exact ((coinLogPotential_le_iff_mem_Icc hT hz C l.2).mp hpot).1

/-- Binary equality for `coinCumLogPotentialUpperInv` against `binaryKLUpperInv` at `C / T`. -/
theorem coinCumLogPotentialUpperInv_eq_binaryKLUpperInv_of_binary {z : Fin T → ℝ}
    (hbin : ∀ t : Fin T, z t = 0 ∨ z t = 1) (C : ℝ≥0∞) :
    coinCumLogPotentialUpperInv z C =
      binaryKLUpperInv ⟨sampleMean z, sampleMean_mem_Icc_of_binary hbin⟩ (C / (T : ℝ≥0∞)) := by
  rw [coinCumLogPotentialUpperInv_eq_div hT]
  exact coinLogPotentialUpperInv_eq_binaryKLUpperInv_of_binary hT hbin (C / (T : ℝ≥0∞))

/-- Binary equality for `coinCumLogPotentialLowerInv` against `binaryKLLowerInv` at `C / T`. -/
theorem coinCumLogPotentialLowerInv_eq_binaryKLLowerInv_of_binary {z : Fin T → ℝ}
    (hbin : ∀ t : Fin T, z t = 0 ∨ z t = 1) (C : ℝ≥0∞) :
    coinCumLogPotentialLowerInv z C =
      binaryKLLowerInv ⟨sampleMean z, sampleMean_mem_Icc_of_binary hbin⟩ (C / (T : ℝ≥0∞)) := by
  rw [coinCumLogPotentialLowerInv_eq_div hT]
  exact coinLogPotentialLowerInv_eq_binaryKLLowerInv_of_binary hT hbin (C / (T : ℝ≥0∞))
end BinaryInverseBridge

/-! ### Borel measurability of random sublevel inverses -/
private lemma measurable_of_fin_zero {Ω : Type*} [MeasurableSpace Ω]
    (f : (Fin 0 → ℝ) → ℝ) (Z : Ω → Fin 0 → ℝ) : Measurable fun ω ↦ f (Z ω) := by
  simp_rw [show ∀ ω, Z ω = Fin.elim0 from fun _ ↦ Subsingleton.elim _ _]; exact measurable_const

section InvMeasurable
variable {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → Fin T → ℝ}
  (hZ : Measurable Z) (hZ_mem : ∀ ω (t : Fin T), Z ω t ∈ Icc (0 : ℝ) 1)
include hZ hZ_mem

/-- Measurability of `ω ↦ coinLogPotentialUpperInv (Z ω) C`. -/
theorem measurable_coinLogPotentialUpperInv_comp (C : ℝ≥0∞) :
    Measurable fun ω ↦ coinLogPotentialUpperInv (Z ω) C := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact measurable_of_fin_zero (fun z ↦ coinLogPotentialUpperInv z C) Z
  refine measurable_of_Ioi fun a ↦ ?_
  rw [show (_ ⁻¹' Ioi a) = {ω : Ω | a < coinLogPotentialUpperInv (Z ω) C} from rfl]
  rcases lt_or_ge a 0 with ha | ha
  · rw [show {ω : Ω | a < coinLogPotentialUpperInv (Z ω) C} = univ from eq_univ_of_forall fun ω ↦
      ha.trans_le (coinLogPotentialUpperInv_mem_Icc hT (hZ_mem ω) C).1]
    exact MeasurableSet.univ
  rw [show {ω : Ω | a < coinLogPotentialUpperInv (Z ω) C} = {ω : Ω | a < sampleMean (Z ω)} ∪
      ⋃ q : ℚ, {ω : Ω | a < (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ coinLogPotential (Z ω) q ≤ C} by
    ext ω; simp only [mem_ofPred_eq, mem_union, mem_iUnion]
    exact lt_coinLogPotentialUpperInv_iff hT (hZ_mem ω) C ha]
  refine MeasurableSet.union (isOpen_Ioi.measurableSet.preimage (measurable_sampleMean.comp hZ))
    (MeasurableSet.iUnion fun q ↦ ?_)
  by_cases hq : a < (q : ℝ) ∧ (q : ℝ) ≤ 1
  · simpa [hq] using measurableSet_le
      (measurable_coinLogPotential.comp (hZ.prodMk measurable_const)) measurable_const
  · rw [show {ω : Ω | a < (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ coinLogPotential (Z ω) q ≤ C} = ∅ from
      eq_empty_of_forall_notMem fun _ h ↦ hq ⟨h.1, h.2.1⟩]; exact MeasurableSet.empty

/-- Measurability of `ω ↦ coinLogPotentialLowerInv (Z ω) C`. -/
theorem measurable_coinLogPotentialLowerInv_comp (C : ℝ≥0∞) :
    Measurable fun ω ↦ coinLogPotentialLowerInv (Z ω) C := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact measurable_of_fin_zero (fun z ↦ coinLogPotentialLowerInv z C) Z
  simp_rw [coinLogPotentialLowerInv_eq_one_sub hT (hZ_mem _) C]
  exact measurable_const.sub (measurable_coinLogPotentialUpperInv_comp
    (Measurable.of_eval fun t ↦ measurable_const.sub ((measurable_pi_apply t).comp hZ))
    (fun ω ↦ one_sub_mem_Icc (hZ_mem ω)) C)

/-- Measurability of `ω ↦ coinCumLogPotentialUpperInv (Z ω) C`. -/
theorem measurable_coinCumLogPotentialUpperInv_comp (C : ℝ≥0∞) :
    Measurable fun ω ↦ coinCumLogPotentialUpperInv (Z ω) C := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact measurable_of_fin_zero (fun z ↦ coinCumLogPotentialUpperInv z C) Z
  simp_rw [coinCumLogPotentialUpperInv_eq_div hT]
  exact measurable_coinLogPotentialUpperInv_comp hZ hZ_mem _

/-- Measurability of `ω ↦ coinCumLogPotentialLowerInv (Z ω) C`. -/
theorem measurable_coinCumLogPotentialLowerInv_comp (C : ℝ≥0∞) :
    Measurable fun ω ↦ coinCumLogPotentialLowerInv (Z ω) C := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact measurable_of_fin_zero (fun z ↦ coinCumLogPotentialLowerInv z C) Z
  simp_rw [coinCumLogPotentialLowerInv_eq_div hT]
  exact measurable_coinLogPotentialLowerInv_comp hZ hZ_mem _
end InvMeasurable

private lemma measurable_coe_unitInterval_pi :
    Measurable fun (z : Fin T → unitInterval) (t : Fin T) ↦ (z t : ℝ) :=
  Measurable.of_eval fun t ↦ continuous_subtype_val.measurable.comp (measurable_pi_apply t)

/-- Measurability of `coinLogPotentialUpperInv` on `Fin T → unitInterval`. -/
theorem measurable_coinLogPotentialUpperInv_unitInterval (C : ℝ≥0∞) :
    Measurable fun z : Fin T → unitInterval ↦ coinLogPotentialUpperInv (fun t ↦ (z t : ℝ)) C :=
  measurable_coinLogPotentialUpperInv_comp measurable_coe_unitInterval_pi (fun z t ↦ (z t).2) C

/-- Measurability of `coinLogPotentialLowerInv` on `Fin T → unitInterval`. -/
theorem measurable_coinLogPotentialLowerInv_unitInterval (C : ℝ≥0∞) :
    Measurable fun z : Fin T → unitInterval ↦ coinLogPotentialLowerInv (fun t ↦ (z t : ℝ)) C :=
  measurable_coinLogPotentialLowerInv_comp measurable_coe_unitInterval_pi (fun z t ↦ (z t).2) C

/-- Measurability of `coinCumLogPotentialUpperInv` on `Fin T → unitInterval`. -/
theorem measurable_coinCumLogPotentialUpperInv_unitInterval (C : ℝ≥0∞) :
    Measurable fun z : Fin T → unitInterval ↦ coinCumLogPotentialUpperInv (fun t ↦ (z t : ℝ)) C :=
  measurable_coinCumLogPotentialUpperInv_comp measurable_coe_unitInterval_pi (fun z t ↦ (z t).2) C

/-- Measurability of `coinCumLogPotentialLowerInv` on `Fin T → unitInterval`. -/
theorem measurable_coinCumLogPotentialLowerInv_unitInterval (C : ℝ≥0∞) :
    Measurable fun z : Fin T → unitInterval ↦ coinCumLogPotentialLowerInv (fun t ↦ (z t : ℝ)) C :=
  measurable_coinCumLogPotentialLowerInv_comp measurable_coe_unitInterval_pi (fun z t ↦ (z t).2) C
end SublevelInverses

/-! ### Empirical-variance Bernstein upper bound and width lower bound -/
section EmpiricalVarianceBounds
private lemma log_one_add_mul_ge {lam x : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    lam * x - lam ^ 2 * x ^ 2 / (2 * (1 - lam)) ≤ Real.log (1 + lam * x) := by
  set u := lam * x; have h1ml : 0 < 1 - lam := sub_pos.mpr hl1
  have hum : u ∈ Icc (-lam) lam := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  let h : ℝ → ℝ := fun y ↦ Real.log (1 + y) - y + y ^ 2 / (2 * (1 - lam))
  have hd (y : ℝ) (hy : y ∈ Icc (-lam) lam) : HasDerivAt h ((1 + y)⁻¹ - 1 + y / (1 - lam)) y := by
    have hyp : (0 : ℝ) < 1 + y := by linarith [hy.1]
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + y)⁻¹ y := by
      simpa using ((hasDerivAt_id y).const_add 1).log hyp.ne'
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * (1 - lam))) (y / (1 - lam)) y := by
      convert (hasDerivAt_pow 2 y).div_const (2 * (1 - lam)) using 1; field_simp [h1ml.ne']; ring
    exact (h1.sub (hasDerivAt_id y)).add h2
  have hdeq (y : ℝ) (hy : 0 < 1 + y) :
      (1 + y)⁻¹ - 1 + y / (1 - lam) = y * (y + lam) / ((1 + y) * (1 - lam)) := by
    field_simp [hy.ne', h1ml.ne']; ring
  have hc : ContinuousOn h (Icc (-lam) lam) := fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt
  have hdf : DifferentiableOn ℝ h (Icc (-lam) lam) :=
    fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt
  have h0_le : h 0 ≤ h u := by
    rcases le_or_gt 0 u with hu0 | hu0
    · have hs : Icc 0 lam ⊆ Icc (-lam) lam := Icc_subset_Icc (by linarith) le_rfl
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 lam) (hc.mono hs)
        (hdf.mono (interior_subset.trans hs)) (fun y hy ↦ ?_) ⟨le_rfl, hl0⟩ ⟨hu0, hum.2⟩ hu0
      have hym := hs (interior_subset hy); have hyp : 0 < 1 + y := by linarith [hym.1]
      rw [(hd y hym).deriv, hdeq y hyp]; have : 0 ≤ y := (interior_subset hy).1; positivity
    · have hs : Icc (-lam) 0 ⊆ Icc (-lam) lam := Icc_subset_Icc le_rfl hl0
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-lam) 0) (hc.mono hs)
        (hdf.mono (interior_subset.trans hs)) (fun y hy ↦ ?_)
        ⟨hum.1, hu0.le⟩ ⟨by linarith, le_rfl⟩ hu0.le
      have hym := hs (interior_subset hy); have hyp : 0 < 1 + y := by linarith [hym.1]
      rw [(hd y hym).deriv, hdeq y hyp]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (interior_subset hy).2 (by linarith [hym.1]))
        (mul_nonneg hyp.le h1ml.le)
  have hsq : u ^ 2 / (2 * (1 - lam)) = lam ^ 2 * x ^ 2 / (2 * (1 - lam)) := by dsimp [u]; ring
  rw [show h 0 = 0 by simp [h]] at h0_le; dsimp only [h] at h0_le; linarith

variable {T : ℕ} (hT : 1 ≤ T) {z : Fin T → ℝ} (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1)
include hT hz

private lemma sub_sampleMean_le_of_coinLogPotential_le {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hmean : sampleMean z ≤ μ) {c : ℝ} (hc : 0 ≤ c)
    (hpot : coinLogPotential z μ ≤ ENNReal.ofReal c) :
    μ - sampleMean z ≤ 8 * c / 3 + Real.sqrt (4 * c * sampleVariance z) := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  set Δ := μ - sampleMean z; set V := sampleVariance z; have hV : 0 ≤ V := sampleVariance_nonneg z
  rcases (sub_nonneg.mpr hmean).eq_or_lt with hΔ0 | hΔpos
  · rw [show Δ = 0 from hΔ0.symm]; positivity
  have hμ1 : μ < 1 := by
    by_contra hge; rw [le_antisymm hμ.2 (not_lt.mp hge), coinLogPotential_one] at hpot
    have hall : ¬∀ t : Fin T, z t = 1 := fun h ↦ by
      linarith [(sampleMean_eq_one_iff fun t ↦ (hz t).2).mpr h, hΔpos, hμ.2]
    simp only [hall, ↓reduceIte] at hpot; exact ENNReal.ofReal_ne_top (top_unique hpot)
  have hμ0 : 0 < μ := lt_of_le_of_lt (sampleMean_mem_Icc_zero_one hz).1 (by linarith)
  rcases le_or_gt (1 / 8 : ℝ) c with hc_big | hc_small
  · have hkl := (ofReal_two_mul_sq_sub_le_binaryKL
      ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩ ⟨μ, hμ⟩).trans
      ((binaryKL_sampleMean_le_coinLogPotential hT hz ⟨μ, hμ⟩).trans hpot)
    rw [ENNReal.ofReal_le_ofReal_iff hc] at hkl; dsimp only at hkl
    have : 2 * Δ ^ 2 ≤ c := by linarith [show (sampleMean z - μ) ^ 2 = Δ ^ 2 by dsimp [Δ]; ring]
    exact (by nlinarith [sq_nonneg (Δ - 8 * c / 3)] : Δ ≤ 8 * c / 3).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  set lam := Δ / (V + Δ ^ 2 + Δ); have hden : 0 < V + Δ ^ 2 + Δ := by positivity
  have hl0 : 0 ≤ lam := by positivity
  have hl1 : lam < 1 := (div_lt_one hden).mpr (by nlinarith [sq_pos_of_pos hΔpos])
  have h1ml : 1 - lam = (V + Δ ^ 2) / (V + Δ ^ 2 + Δ) := by dsimp [lam]; field_simp [hden.ne']; ring
  have hpos : ∀ t : Fin T, 0 < 1 + (-lam) * (z t - μ) := fun t ↦ by
    rw [show 1 + (-lam) * (z t - μ) = 1 + lam * (μ - z t) by ring]
    nlinarith [(hz t).1, (hz t).2, hμ.1, hμ.2, hl0, hl1]
  have hobj := (coinBettingObj_le_coinLogPotential z ⟨hμ0, hμ1⟩
    ⟨by linarith [(one_lt_inv₀ (sub_pos.mpr hμ1)).mpr (by linarith)],
      (neg_nonpos.mpr hl0).trans (inv_nonneg.mpr hμ0.le)⟩).trans hpot
  rw [coinBettingObj_of_pos hpos, ENNReal.ofReal_le_ofReal_iff hc] at hobj
  have hsum : (T : ℝ)⁻¹ * ∑ t : Fin T,
      (lam * (μ - z t) - lam ^ 2 * (μ - z t) ^ 2 / (2 * (1 - lam))) ≤ c :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ by
      have := log_one_add_mul_ge (x := μ - z t) hl0 hl1
        ⟨by linarith [(hz t).2, hμ.1], by linarith [(hz t).1, hμ.2]⟩
      rwa [show 1 + lam * (μ - z t) = 1 + (-lam) * (z t - μ) by ring] at this)
      (by positivity)).trans hobj
  have hsum1 : (T : ℝ)⁻¹ * ∑ t : Fin T, (μ - z t) = Δ := by
    simp_rw [show ∀ t : Fin T, μ - z t = -(z t - μ) from fun _ ↦ by ring]
    rw [Finset.sum_neg_distrib, mul_neg, inv_mul_sum_sub hT z μ]; dsimp [Δ]; ring
  have hsum2 : (T : ℝ)⁻¹ * ∑ t : Fin T, (μ - z t) ^ 2 = V + Δ ^ 2 := by
    simp_rw [show ∀ t : Fin T, (μ - z t) ^ 2 = (z t - μ) ^ 2 from fun _ ↦ by ring]
    rw [inv_mul_sum_sq_sub hT z μ, show (sampleMean z - μ) ^ 2 = Δ ^ 2 by dsimp [Δ]; ring]
  have hlhs : (T : ℝ)⁻¹ * ∑ t : Fin T,
      (lam * (μ - z t) - lam ^ 2 * (μ - z t) ^ 2 / (2 * (1 - lam))) =
      Δ ^ 2 / (2 * (V + Δ ^ 2 + Δ)) := by
    rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum, mul_left_comm, hsum1]
    simp_rw [show ∀ t : Fin T, lam ^ 2 * (μ - z t) ^ 2 / (2 * (1 - lam)) =
      (lam ^ 2 / (2 * (1 - lam))) * (μ - z t) ^ 2 from fun _ ↦ by ring]
    rw [← Finset.mul_sum, mul_left_comm, hsum2, h1ml]
    have hVD : V + Δ ^ 2 ≠ 0 := by positivity
    dsimp [lam]; field_simp [hden.ne', hVD]; ring
  rw [hlhs, div_le_iff₀ (by positivity)] at hsum
  set a := 1 - 2 * c; have ha : 3 / 4 < a := by dsimp [a]; linarith
  set s := Real.sqrt (2 * c * a * V); have hsq : s ^ 2 = _ := Real.sq_sqrt (by positivity)
  have hstep : a * Δ ≤ 2 * c + s := by nlinarith [hsum, hsq, Real.sqrt_nonneg (2 * c * a * V)]
  have hs_le : s ≤ a * Real.sqrt (4 * c * V) := Real.sqrt_le_iff.mpr
    ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [mul_nonneg hc hV, ha]⟩
  nlinarith

/-- **Empirical-variance Bernstein bound**: `coinLogPotential z μ ≤ ofReal c` implies
`|μ - sampleMean z| ≤ 8 * c / 3 + √(4 * c * V̂)`. -/
theorem abs_sub_sampleMean_le_of_coinLogPotential_le {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 ≤ c) (hpot : coinLogPotential z μ ≤ ENNReal.ofReal c) :
    |μ - sampleMean z| ≤ 8 * c / 3 + Real.sqrt (4 * c * sampleVariance z) := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  rcases le_total (sampleMean z) μ with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact sub_sampleMean_le_of_coinLogPotential_le hT hz hμ hle hc hpot
  · rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
    have h := sub_sampleMean_le_of_coinLogPotential_le hT (one_sub_mem_Icc hz)
      ⟨sub_nonneg.mpr hμ.2, by linarith [hμ.1]⟩ (by rw [sampleMean_one_sub]; linarith) hc
      (by rwa [coinLogPotential_symm])
    rw [sampleMean_one_sub, sampleVariance_one_sub] at h; linarith

/-- Empirical-variance upper deviation bound for `coinLogPotentialUpperInv`. -/
theorem coinLogPotentialUpperInv_sub_sampleMean_le {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    coinLogPotentialUpperInv z C - sampleMean z ≤
      8 * C.toReal / 3 + Real.sqrt (4 * C.toReal * sampleVariance z) :=
  (le_abs_self _).trans <| abs_sub_sampleMean_le_of_coinLogPotential_le hT hz
    (coinLogPotentialUpperInv_mem_Icc hT hz C) ENNReal.toReal_nonneg
    (by rw [ENNReal.ofReal_toReal hC]; exact coinLogPotential_upperInv_le hT hz C)

/-- Empirical-variance lower deviation bound for `coinLogPotentialLowerInv`. -/
theorem sampleMean_sub_coinLogPotentialLowerInv_le {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    sampleMean z - coinLogPotentialLowerInv z C ≤
      8 * C.toReal / 3 + Real.sqrt (4 * C.toReal * sampleVariance z) := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩; rw [coinLogPotentialLowerInv_eq_one_sub hT hz C]
  have h := coinLogPotentialUpperInv_sub_sampleMean_le hT (one_sub_mem_Icc hz) hC
  rw [sampleMean_one_sub, sampleVariance_one_sub] at h; linarith

/-- Empirical-variance upper deviation bound for `coinCumLogPotentialUpperInv`. -/
theorem coinCumLogPotentialUpperInv_sub_sampleMean_le {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    coinCumLogPotentialUpperInv z C - sampleMean z ≤
      8 * C.toReal / (3 * (T : ℝ)) + Real.sqrt (4 * C.toReal * sampleVariance z / (T : ℝ)) := by
  rw [coinCumLogPotentialUpperInv_eq_div hT]
  have h := coinLogPotentialUpperInv_sub_sampleMean_le hT hz
    (ENNReal.div_ne_top hC ((Nat.cast_ne_zero (R := ℝ≥0∞) (n := T)).mpr (by omega)))
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast] at h
  rwa [show 8 * (C.toReal / (T : ℝ)) / 3 = 8 * C.toReal / (3 * (T : ℝ)) by ring,
    show 4 * (C.toReal / (T : ℝ)) * sampleVariance z =
      4 * C.toReal * sampleVariance z / (T : ℝ) by ring] at h

/-- Empirical-variance lower deviation bound for `coinCumLogPotentialLowerInv`. -/
theorem sampleMean_sub_coinCumLogPotentialLowerInv_le {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    sampleMean z - coinCumLogPotentialLowerInv z C ≤
      8 * C.toReal / (3 * (T : ℝ)) + Real.sqrt (4 * C.toReal * sampleVariance z / (T : ℝ)) := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩; rw [coinCumLogPotentialLowerInv_eq_one_sub hT hz C]
  have h := coinCumLogPotentialUpperInv_sub_sampleMean_le hT (one_sub_mem_Icc hz) hC
  rw [sampleMean_one_sub, sampleVariance_one_sub] at h; linarith

/-- Quadratic upper bound on `coinLogPotential` near `sampleMean z`. -/
theorem coinLogPotential_add_le_of_le_sampleVariance_div (hV : 0 < sampleVariance z) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ sampleVariance z / 8) :
    coinLogPotential z (sampleMean z + Δ) ≤ ENNReal.ofReal (4 * Δ ^ 2 / sampleVariance z) := by
  set V := sampleVariance z
  rcases hΔ0.eq_or_lt with rfl | hΔpos; · rw [add_zero, coinLogPotential_sampleMean hT hz]; simp
  have hm := sampleMean_mem_Icc_zero_one hz
  have hV_sub : V ≤ 1 - sampleMean z :=
    (sampleVariance_le_mean_mul_one_sub hz).trans (by nlinarith [hm.1, hm.2])
  set μ := sampleMean z + Δ; have hIoo : μ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hm.1], by linarith⟩
  rw [coinLogPotential_eq_iSup_nonpos_of_sampleMean_le hT z hIoo (by linarith)]
  refine iSup₂_le fun α _ ↦ ?_
  by_cases hpos : ∀ t : Fin T, 0 < 1 + α * (z t - μ)
  swap; · rw [coinBettingObj_of_not_pos hpos]; exact bot_le
  rw [coinBettingObj_of_pos hpos]; refine ENNReal.ofReal_le_ofReal ?_
  set α₀ := -(4 * Δ / V); have hα₀_neg : α₀ < 0 := neg_neg_of_pos (div_pos (by linarith) hV)
  have hα₀_ge : -(1 / 2 : ℝ) ≤ α₀ := by dsimp [α₀]; rw [neg_le_neg_iff, div_le_iff₀ hV]; linarith
  have havg_x : (T : ℝ)⁻¹ * ∑ t : Fin T, (z t - μ) = -Δ := by
    rw [inv_mul_sum_sub hT z μ]; dsimp [μ]; ring
  rcases le_or_gt α₀ α with hge | hlt
  · refine ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ by
      simpa using Real.log_le_sub_one_of_pos (hpos t)) (by positivity)).trans_eq
      (by rw [← Finset.mul_sum, mul_left_comm, havg_x]; ring)).trans <|
      (mul_le_mul_of_nonneg_right (by dsimp [α₀] at hge; linarith : -α ≤ 4 * Δ / V)
        hΔpos.le).trans_eq (by ring)
  have hpt (t : Fin T) : Real.log (1 + α * (z t - μ)) ≤
      α * (z t - μ) + (2 / 3 : ℝ) * (α - α₀) * (-α₀) * (z t - μ) ^ 2 := by
    set x := z t - μ; set d := 1 + α₀ * x
    have hd_lo : (1 / 2 : ℝ) ≤ d := by
      dsimp [d, x]; nlinarith [(hz t).1, (hz t).2, hIoo.1, hIoo.2, hα₀_ge, hα₀_neg]
    have hd_hi : d ≤ 3 / 2 := by
      dsimp [d, x]; nlinarith [(hz t).1, (hz t).2, hIoo.1, hIoo.2, hα₀_ge, hα₀_neg]
    have hd0 : 0 < d := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hpos t) hd0)
    rw [Real.log_div (hpos t).ne' hd0.ne'] at h1
    have heq1 : (1 + α * x) / d - 1 = (α - α₀) * (x / d) := by
      rw [mul_div_assoc', sub_eq_iff_eq_add, div_eq_iff hd0.ne', add_mul, one_mul,
        div_mul_cancel₀ _ hd0.ne']; dsimp [d]; ring
    have heq2 : x / d = x + (-α₀) * x ^ 2 / d := by
      rw [div_eq_iff hd0.ne', add_mul, div_mul_cancel₀ _ hd0.ne']; dsimp [d]; ring
    have h2 : Real.log d ≤ α₀ * x := by simpa [d] using Real.log_le_sub_one_of_pos hd0
    have h3 : (2 / 3 : ℝ) * (-α₀) * x ^ 2 ≤ (-α₀) * x ^ 2 / d :=
      (by ring : (2 / 3 : ℝ) * (-α₀) * x ^ 2 = (-α₀) * x ^ 2 / (3 / 2 : ℝ)).trans_le <|
        div_le_div_of_nonneg_left (mul_nonneg (neg_nonneg.mpr hα₀_neg.le) (sq_nonneg _)) hd0 hd_hi
    nlinarith [heq1, heq2, hlt]
  have havg_sq : (T : ℝ)⁻¹ * ∑ t : Fin T, (z t - μ) ^ 2 = V + Δ ^ 2 := by
    rw [inv_mul_sum_sq_sub hT z μ, show (sampleMean z - μ) ^ 2 = Δ ^ 2 by dsimp [μ]; ring]
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ hpt t)
    (by positivity : (0 : ℝ) ≤ (T : ℝ)⁻¹)
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, mul_left_comm, havg_x,
    ← Finset.mul_sum, mul_left_comm, havg_sq] at hsum
  nlinarith [hlt, show (-α₀) * V = 4 * Δ by dsimp [α₀]; field_simp [hV.ne'],
    mul_nonneg (neg_nonneg.mpr hα₀_neg.le) (sq_nonneg Δ),
    show (-α₀) * Δ = 4 * Δ ^ 2 / V by dsimp [α₀]; ring]

/-- Matching one-sided upper width lower bound for `coinLogPotentialUpperInv`. -/
theorem le_coinLogPotentialUpperInv_sub_sampleMean {c : ℝ} (hc : 0 ≤ c) :
    min (sampleVariance z / 8) (Real.sqrt (sampleVariance z * c) / 2) ≤
      coinLogPotentialUpperInv z (ENNReal.ofReal c) - sampleMean z := by
  set V := sampleVariance z
  rcases (sampleVariance_nonneg z).eq_or_lt with hV0 | hVpos
  · rw [show V = 0 from hV0.symm, zero_div, zero_mul, Real.sqrt_zero, zero_div, min_self]
    exact sub_nonneg.mpr (sampleMean_le_coinLogPotentialUpperInv hT hz _)
  set r := min (V / 8) (Real.sqrt (V * c) / 2); have hm := sampleMean_mem_Icc_zero_one hz
  have hr0 : 0 ≤ r := le_min (by positivity) (by positivity)
  have hV_sub : V ≤ 1 - sampleMean z :=
    (sampleVariance_le_mean_mul_one_sub hz).trans (by nlinarith [hm.1, hm.2])
  have hpot : coinLogPotential z (sampleMean z + r) ≤ ENNReal.ofReal c := by
    refine (coinLogPotential_add_le_of_le_sampleVariance_div hT hz hVpos hr0
      (min_le_left _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ hVpos]; have hrm : r ≤ Real.sqrt (V * c) / 2 := min_le_right _ _
    have hsq : r ^ 2 ≤ (Real.sqrt (V * c) / 2) ^ 2 := by nlinarith
    rw [div_pow, Real.sq_sqrt (mul_nonneg hVpos.le hc)] at hsq; linarith
  have hle : sampleMean z + r ≤ coinLogPotentialUpperInv z (ENNReal.ofReal c) :=
    le_csSup (sublevel_bddAbove z (ENNReal.ofReal c))
      ⟨⟨by linarith [hm.1], by linarith [min_le_left (V / 8) (Real.sqrt (V * c) / 2)]⟩, hpot⟩
  linarith

/-- Matching one-sided lower width lower bound for `coinLogPotentialLowerInv`. -/
theorem le_sampleMean_sub_coinLogPotentialLowerInv {c : ℝ} (hc : 0 ≤ c) :
    min (sampleVariance z / 8) (Real.sqrt (sampleVariance z * c) / 2) ≤
      sampleMean z - coinLogPotentialLowerInv z (ENNReal.ofReal c) := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩; rw [coinLogPotentialLowerInv_eq_one_sub hT hz _]
  have h := le_coinLogPotentialUpperInv_sub_sampleMean hT (one_sub_mem_Icc hz) hc
  rw [sampleMean_one_sub, sampleVariance_one_sub] at h; linarith

/-- Two-sided width lower bound: `2 * min (V̂ / 8) (√(V̂ * c) / 2) ≤ upperInv - lowerInv`. -/
theorem two_mul_min_le_coinLogPotentialUpperInv_sub_lowerInv {c : ℝ} (hc : 0 ≤ c) :
    2 * min (sampleVariance z / 8) (Real.sqrt (sampleVariance z * c) / 2) ≤
      coinLogPotentialUpperInv z (ENNReal.ofReal c) -
        coinLogPotentialLowerInv z (ENNReal.ofReal c) := by
  linarith [le_coinLogPotentialUpperInv_sub_sampleMean hT hz hc,
    le_sampleMean_sub_coinLogPotentialLowerInv hT hz hc]

/-- Cumulative two-sided width lower bound scaling with `√(V̂ * (c / T))`. -/
theorem two_mul_min_le_coinCumLogPotentialUpperInv_sub_lowerInv {c : ℝ} (hc : 0 ≤ c) :
    2 * min (sampleVariance z / 8) (Real.sqrt (sampleVariance z * (c / (T : ℝ))) / 2) ≤
      coinCumLogPotentialUpperInv z (ENNReal.ofReal c) -
        coinCumLogPotentialLowerInv z (ENNReal.ofReal c) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  rw [coinCumLogPotentialUpperInv_eq_div hT, coinCumLogPotentialLowerInv_eq_div hT,
    show ENNReal.ofReal c / (T : ℝ≥0∞) = ENNReal.ofReal (c / (T : ℝ)) by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos hTpos]]
  exact two_mul_min_le_coinLogPotentialUpperInv_sub_lowerInv hT hz (div_nonneg hc hTpos.le)
end EmpiricalVarianceBounds

/-- Positive non-vacuity witness on `Fin 2 → ℝ` using the balanced binary sample `![0, 1]`. -/
theorem exists_nontrivial_coinLogPotential_witness :
    ∃ z : Fin 2 → ℝ, (∀ t, z t ∈ Icc (0 : ℝ) 1) ∧ sampleMean z = 1 / 2 ∧
      sampleVariance z = 1 / 4 ∧ coinLogPotential z (1 / 2) = 0 ∧
      coinLogPotentialLowerInv z (ENNReal.ofReal 1) <
        coinLogPotentialUpperInv z (ENNReal.ofReal 1) := by
  have hm : sampleMean (![0, 1] : Fin 2 → ℝ) = 1 / 2 := by simp [Fin.sum_univ_two]
  have hV : sampleVariance (![0, 1] : Fin 2 → ℝ) = 1 / 4 := by
    simp [sampleVariance_apply, Fin.sum_univ_two]; norm_num
  have hz : ∀ t : Fin 2, (![0, 1] : Fin 2 → ℝ) t ∈ Icc 0 1 := fun t ↦ by fin_cases t <;> norm_num
  refine ⟨![0, 1], hz, hm, hV, hm ▸ coinLogPotential_sampleMean (by omega) hz, ?_⟩
  have hw := two_mul_min_le_coinLogPotentialUpperInv_sub_lowerInv (by omega) hz zero_le_one
  rw [hV] at hw
  linarith [show (0 : ℝ) < 2 * min ((1 / 4 : ℝ) / 8)
    (Real.sqrt ((1 / 4 : ℝ) * 1) / 2) by norm_num]

end ProbabilityTheory
