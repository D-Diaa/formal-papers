/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.HigherSidon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.PadicDecoupling
import PaperLib.Combinatorics.Additive.SchoenBSG
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Low-Energy Decompositions, Unconditional Base Cases, and Sum–Product Bounds

This module introduces the canonical predicates for higher-order low-energy decompositions of
finite integer sets (`PaperLib.Finset.LowEnergyDecompBound` and
`PaperLib.Finset.MudgalLowEnergyDecomp`), proves their monotonicity and asymptotic threshold APIs,
establishes the unconditional cases `s = 1` and `s = 2` (via the Balog–Wooley decomposition) under
standard Lean axioms together with sharpness refutations for exponents `η > s`, and derives the
Cauchy–Schwarz many-fold sum–product lower bounds. It also provides positivity and `Filter.atTop`
divergence lemmas for the iterated logarithmic saving factor
`(log (log s) / log (log (log s))) ^ (1 / 2)`.

## Main definitions

* `PaperLib.Finset.LowEnergyDecompBound`: order-`s` low-energy decomposition predicate on
  `Finset ℤ` with saving `η` and constant `C`.
* `PaperLib.Finset.MudgalLowEnergyDecomp`: uniform iterated-logarithmic low-energy decomposition
  predicate across all `16 ≤ s`.

## Main results

* `PaperLib.Real.one_lt_log_log_of_sixteen_le`, `PaperLib.Real.log_log_log_pos_of_sixteen_le`,
  `PaperLib.Real.one_lt_log_log_div_log_log_log_rpow_of_sixteen_le`,
  `PaperLib.Real.tendsto_log_log_div_log_log_log_atTop`:
  positivity for `16 ≤ s` and `Filter.atTop` divergence of the iterated-logarithm exponent.
* `PaperLib.Finset.LowEnergyDecompBound.mono_const`,
  `PaperLib.Finset.LowEnergyDecompBound.mono_exp`, `PaperLib.Finset.LowEnergyDecompBound.mono`,
  `PaperLib.Finset.MudgalLowEnergyDecomp.mono`,
  `PaperLib.Finset.MudgalLowEnergyDecomp.exists_lowEnergyDecompBound`,
  `PaperLib.Finset.MudgalLowEnergyDecomp.exists_nat_forall_lowEnergyDecompBound`:
  monotonicity and asymptotic threshold extraction API.
* `PaperLib.Finset.lowEnergyDecompBound_one_of_one_le`, `PaperLib.Finset.lowEnergyDecompBound_one`,
  `PaperLib.Finset.exists_lowEnergyDecompBound_two`,
  `PaperLib.Finset.not_lowEnergyDecompBound_of_gt`, `PaperLib.Finset.LowEnergyDecompBound.exp_le`,
  `PaperLib.Finset.not_mudgalLowEnergyDecomp_of_sixteen_le`:
  unconditional `η = 1` bound for all `1 ≤ s`, unconditional Balog–Wooley `s = 2` bound with
  `η = 1 + 1 / 25`, and sharpness refutations for `η > s` and `16 ≤ D`.
* `PaperLib.Finset.card_sumset_add_card_prodset_ge_of_lowEnergyDecompBound_nonempty`,
  `PaperLib.Finset.card_sumset_add_card_prodset_ge_of_lowEnergyDecompBound`,
  `PaperLib.Finset.exists_sum_product_of_mudgalLowEnergyDecomp`,
  `PaperLib.Finset.exists_sum_product_two`:
  Cauchy–Schwarz `s`-fold sum–product lower bounds from low-energy decompositions.

## References

* G. Shakan, *On higher energy decompositions and the sum–product phenomenon*, Math. Proc.
  Cambridge Philos. Soc. **167** (2019), 599–617, `doi:10.1017/s0305004118000506`.
* M. Rudnev, I. D. Shkredov, and S. Stevens, *On the energy variant of the sum-product conjecture*,
  Rev. Mat. Iberoam. **36** (2020), 207–232, `doi:10.4171/rmi/1126`.
* A. Balog and T. D. Wooley, *A low-energy decomposition theorem*, Q. J. Math. **68** (2017),
  207–226.
* J. Solymosi, *Bounding multiplicative energy by the sumset*, Adv. Math. **222** (2009), 402–408,
  `doi:10.1016/j.aim.2009.04.006`.
* G. Elekes, *On the number of sums and products*, Acta Arith. **81** (1997), 365–367,
  `doi:10.4064/aa-81-4-365-367`.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511755149`.
* M. B. Nathanson, *Additive Number Theory*, Springer, 1996, `doi:10.1007/978-1-4757-3845-2`.
-/

public section

open Filter Finset
open scoped Pointwise Combinatorics.Additive Topology

/-! ### Iterated-Logarithm Positivity and Asymptotics -/

namespace PaperLib.Real

/-- For every natural number `s ≥ 16`, `1 < log (log s)` since `exp 1 < 4 * log 2 = log 16`. -/
theorem one_lt_log_log_of_sixteen_le {s : ℕ} (hs : 16 ≤ s) :
    1 < Real.log (Real.log s) := by
  have hexp : Real.exp 1 < Real.log 16 := by
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
      norm_num
    have he := Real.exp_one_lt_d9
    have hl2 := Real.log_two_gt_d9
    linarith
  have hlog_le : Real.log (16 : ℝ) ≤ Real.log (s : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hs)
  have hexp_lt : Real.exp 1 < Real.log (s : ℝ) := hexp.trans_le hlog_le
  have h1 := Real.log_lt_log (Real.exp_pos 1) hexp_lt
  rwa [Real.log_exp] at h1

/-- For every natural number `s ≥ 16`, the triple logarithm `log (log (log s))` is strictly
positive. -/
theorem log_log_log_pos_of_sixteen_le {s : ℕ} (hs : 16 ≤ s) :
    0 < Real.log (Real.log (Real.log s)) :=
  Real.log_pos (one_lt_log_log_of_sixteen_le hs)

/-- For every natural number `s ≥ 16`, the iterated-logarithm factor
`(log (log s) / log (log (log s))) ^ (1 / 2)` exceeds `1`. -/
theorem one_lt_log_log_div_log_log_log_rpow_of_sixteen_le {s : ℕ} (hs : 16 ≤ s) :
    1 < (Real.log (Real.log s) / Real.log (Real.log (Real.log s))) ^ ((1 : ℝ) / 2) := by
  have hll : 1 < Real.log (Real.log s) := one_lt_log_log_of_sixteen_le hs
  have hlll_pos : 0 < Real.log (Real.log (Real.log s)) := Real.log_pos hll
  have hlll_lt : Real.log (Real.log (Real.log s)) < Real.log (Real.log s) :=
    (Real.log_lt_iff_lt_exp (zero_lt_one.trans hll)).mpr
      (by linarith [Real.add_one_le_exp (Real.log (Real.log s))])
  have hdiv : 1 < Real.log (Real.log s) / Real.log (Real.log (Real.log s)) :=
    (one_lt_div hlll_pos).mpr hlll_lt
  exact Real.one_lt_rpow hdiv (by norm_num)

/-- The iterated-logarithm factor `(log (log s) / log (log (log s))) ^ (1 / 2)` tends to `atTop`
along `s : ℕ`. -/
theorem tendsto_log_log_div_log_log_log_atTop :
    Filter.Tendsto
      (fun s : ℕ ↦ (Real.log (Real.log s) / Real.log (Real.log (Real.log s))) ^ ((1 : ℝ) / 2))
      Filter.atTop Filter.atTop := by
  have h_log_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h_pos : ∀ᶠ x : ℝ in atTop, Real.log x / x ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (zero_lt_one.trans hx)
  have h_gt : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_log_div h_pos
  have h_x_div_log : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
    have hinv := tendsto_inv_nhdsGT_zero.comp h_gt
    simpa only [Function.comp_def, inv_div] using hinv
  have h_rpow : Tendsto (fun x : ℝ ↦ (x / Real.log x) ^ ((1 : ℝ) / 2)) atTop atTop :=
    (_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h_x_div_log
  have h_ll : Tendsto (fun s : ℕ ↦ Real.log (Real.log (s : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact h_rpow.comp h_ll

end PaperLib.Real

/-! ### Higher-Energy Helper Identities and Canonical Low-Energy Decomposition Predicates -/

namespace PaperLib.Finset

section Predicates

/-- **Order-`s` low-energy decomposition bound** on `Finset ℤ` with saving `η` and constant `C`:
`0 < C`, and every finite subset `A ⊆ ℤ` partitions into disjoint subsets `B, C'` with `B ∪ C' = A`,
`E_{s,2}(B) ≤ C * |A|^{2s - η}`, and `M_{s,2}(C') ≤ C * |C'|^{2s - η}`. -/
@[expose] def LowEnergyDecompBound (s : ℕ) (η C : ℝ) : Prop :=
  0 < C ∧ ∀ A : Finset ℤ, ∃ B C' : Finset ℤ,
    Disjoint B C' ∧
    B ∪ C' = A ∧
    (addHigherEnergy s 2 B : ℝ) ≤ C * (#A : ℝ) ^ ((2 * s : ℝ) - η) ∧
    (mulHigherEnergy s 2 C' : ℝ) ≤ C * (#C' : ℝ) ^ ((2 * s : ℝ) - η)

/-- Characterization of `PaperLib.Finset.LowEnergyDecompBound`. -/
@[grind =]
theorem lowEnergyDecompBound_iff {s : ℕ} {η C : ℝ} :
    LowEnergyDecompBound s η C ↔
      0 < C ∧ ∀ A : Finset ℤ, ∃ B C' : Finset ℤ,
        Disjoint B C' ∧
        B ∪ C' = A ∧
        (addHigherEnergy s 2 B : ℝ) ≤ C * (#A : ℝ) ^ ((2 * s : ℝ) - η) ∧
        (mulHigherEnergy s 2 C' : ℝ) ≤ C * (#C' : ℝ) ^ ((2 * s : ℝ) - η) :=
  Iff.rfl

/-- Positivity of the constant `C` in `PaperLib.Finset.LowEnergyDecompBound s η C`. -/
theorem LowEnergyDecompBound.pos {s : ℕ} {η C : ℝ} (h : LowEnergyDecompBound s η C) :
    0 < C :=
  h.1

/-- Partition witness extraction from `PaperLib.Finset.LowEnergyDecompBound s η C` for a given
`A`. -/
theorem LowEnergyDecompBound.exists_partition {s : ℕ} {η C : ℝ}
    (h : LowEnergyDecompBound s η C) (A : Finset ℤ) :
    ∃ B C' : Finset ℤ,
      Disjoint B C' ∧
      B ∪ C' = A ∧
      (addHigherEnergy s 2 B : ℝ) ≤ C * (#A : ℝ) ^ ((2 * s : ℝ) - η) ∧
      (mulHigherEnergy s 2 C' : ℝ) ≤ C * (#C' : ℝ) ^ ((2 * s : ℝ) - η) :=
  h.2 A

/-- Enlarging the constant `C₁ ≤ C₂` preserves `PaperLib.Finset.LowEnergyDecompBound`. -/
theorem LowEnergyDecompBound.mono_const {s : ℕ} {η C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (h : LowEnergyDecompBound s η C₁) : LowEnergyDecompBound s η C₂ := by
  refine ⟨h.1.trans_le hC, fun A ↦ ?_⟩
  obtain ⟨B, C', hdisj, hunion, hEB, hEC⟩ := h.2 A
  exact ⟨B, C', hdisj, hunion,
    hEB.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
    hEC.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩

/-- Decreasing the saving exponent `η₂ ≤ η₁` preserves `PaperLib.Finset.LowEnergyDecompBound`
whenever `1 ≤ s`. -/
theorem LowEnergyDecompBound.mono_exp {s : ℕ} {η₁ η₂ C : ℝ} (hs : 1 ≤ s) (hη : η₂ ≤ η₁)
    (h : LowEnergyDecompBound s η₁ C) : LowEnergyDecompBound s η₂ C := by
  have hC : 0 < C := h.1
  have hexp : (2 * s : ℝ) - η₁ ≤ (2 * s : ℝ) - η₂ := by linarith
  refine ⟨hC, fun A ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · refine ⟨∅, ∅, disjoint_empty_right ∅, union_empty ∅, ?_, ?_⟩
    · rw [addHigherEnergy_empty hs, Nat.cast_zero]
      positivity
    · rw [mulHigherEnergy_empty hs, Nat.cast_zero]
      positivity
  · obtain ⟨B, C', hdisj, hunion, hEB, hEC⟩ := h.2 A
    have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA_ne.card_pos
    have hEB' : (addHigherEnergy s 2 B : ℝ) ≤ C * (#A : ℝ) ^ ((2 * s : ℝ) - η₂) :=
      hEB.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA1 hexp) hC.le)
    refine ⟨B, C', hdisj, hunion, hEB', ?_⟩
    rcases C'.eq_empty_or_nonempty with rfl | hC'_ne
    · rw [mulHigherEnergy_empty hs, Nat.cast_zero]
      positivity
    · have hC'1 : (1 : ℝ) ≤ (#C' : ℝ) := by exact_mod_cast hC'_ne.card_pos
      exact hEC.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hC'1 hexp) hC.le)

/-- Joint monotonicity of `PaperLib.Finset.LowEnergyDecompBound` in `η₂ ≤ η₁` and `C₁ ≤ C₂`
for `1 ≤ s`. -/
theorem LowEnergyDecompBound.mono {s : ℕ} {η₁ η₂ C₁ C₂ : ℝ} (hs : 1 ≤ s) (hη : η₂ ≤ η₁)
    (hC : C₁ ≤ C₂) (h : LowEnergyDecompBound s η₁ C₁) : LowEnergyDecompBound s η₂ C₂ :=
  (h.mono_exp hs hη).mono_const hC

/-- **Mudgal's iterated-logarithmic low-energy decomposition predicate** with constant `D`:
`0 < D`, and for every integer `s ≥ 16`, there exist `η` and `C` with
`D * (log (log s) / log (log (log s))) ^ (1 / 2) ≤ η` and `LowEnergyDecompBound s η C`. -/
@[expose] def MudgalLowEnergyDecomp (D : ℝ) : Prop :=
  0 < D ∧ ∀ s : ℕ, 16 ≤ s → ∃ η C : ℝ,
    D * (Real.log (Real.log s) / Real.log (Real.log (Real.log s))) ^ ((1 : ℝ) / 2) ≤ η ∧
    LowEnergyDecompBound s η C

/-- Characterization of `PaperLib.Finset.MudgalLowEnergyDecomp`. -/
@[grind =]
theorem mudgalLowEnergyDecomp_iff {D : ℝ} :
    MudgalLowEnergyDecomp D ↔
      0 < D ∧ ∀ s : ℕ, 16 ≤ s → ∃ η C : ℝ,
        D * (Real.log (Real.log s) / Real.log (Real.log (Real.log s))) ^ ((1 : ℝ) / 2) ≤ η ∧
        LowEnergyDecompBound s η C :=
  Iff.rfl

/-- Positivity of `D` in `PaperLib.Finset.MudgalLowEnergyDecomp D`. -/
theorem MudgalLowEnergyDecomp.pos {D : ℝ} (h : MudgalLowEnergyDecomp D) : 0 < D :=
  h.1

/-- Decreasing `D` within `(0, ∞)` preserves `PaperLib.Finset.MudgalLowEnergyDecomp`. -/
theorem MudgalLowEnergyDecomp.mono {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD : D₁ ≤ D₂)
    (h : MudgalLowEnergyDecomp D₂) : MudgalLowEnergyDecomp D₁ := by
  refine ⟨hD₁, fun s hs ↦ ?_⟩
  obtain ⟨η, C, hη, hL⟩ := h.2 s hs
  have hr_pos :
      0 < (Real.log (Real.log s) / Real.log (Real.log (Real.log s))) ^ ((1 : ℝ) / 2) :=
    zero_lt_one.trans (PaperLib.Real.one_lt_log_log_div_log_log_log_rpow_of_sixteen_le hs)
  exact ⟨η, C, (mul_le_mul_of_nonneg_right hD hr_pos.le).trans hη, hL⟩

/-- Direct instantiation of `PaperLib.Finset.MudgalLowEnergyDecomp D` at the exact
iterated-logarithm exponent `D * (log (log s) / log (log (log s))) ^ (1 / 2)` for `16 ≤ s`. -/
theorem MudgalLowEnergyDecomp.exists_lowEnergyDecompBound {D : ℝ} (h : MudgalLowEnergyDecomp D)
    {s : ℕ} (hs : 16 ≤ s) :
    ∃ C : ℝ,
      LowEnergyDecompBound s
        (D * (Real.log (Real.log s) / Real.log (Real.log (Real.log s))) ^ ((1 : ℝ) / 2)) C := by
  obtain ⟨η, C, hη, hL⟩ := h.2 s hs
  exact ⟨C, hL.mono_exp (by omega) hη⟩

/-- Under `PaperLib.Finset.MudgalLowEnergyDecomp D`, every prescribed saving threshold `M : ℝ` is
achieved by `PaperLib.Finset.LowEnergyDecompBound s M C` for all sufficiently large `s ≥ 16`. -/
theorem MudgalLowEnergyDecomp.exists_nat_forall_lowEnergyDecompBound {D : ℝ}
    (hM : MudgalLowEnergyDecomp D) (M : ℝ) :
    ∃ s₀ : ℕ, 16 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s → ∃ C : ℝ, LowEnergyDecompBound s M C := by
  have htend : Tendsto
      (fun s : ℕ ↦ D * (Real.log (Real.log s) / Real.log (Real.log (Real.log s))) ^ ((1 : ℝ) / 2))
      atTop atTop :=
    Tendsto.const_mul_atTop hM.pos PaperLib.Real.tendsto_log_log_div_log_log_log_atTop
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp (htend.eventually_ge_atTop M)
  refine ⟨max 16 s₁, le_max_left 16 s₁, fun s hs ↦ ?_⟩
  have hs16 : 16 ≤ s := (le_max_left 16 s₁).trans hs
  obtain ⟨C, hLC⟩ := hM.exists_lowEnergyDecompBound hs16
  exact ⟨C, hLC.mono_exp (by omega) (hs₁ s ((le_max_right 16 s₁).trans hs))⟩

end Predicates

/-! ### Unconditional Base Cases (`s = 1`, `s = 2`) and Sharpness Impossibility -/

section BaseCasesAndSharpness

/-- For every `1 ≤ s`, the trivial partition `B = A, C' = ∅` gives `LowEnergyDecompBound s 1 1`
via `E_{s,2}(A) ≤ |A|^{2s - 1}`. -/
theorem lowEnergyDecompBound_one_of_one_le {s : ℕ} (hs : 1 ≤ s) :
    LowEnergyDecompBound s 1 1 := by
  refine ⟨zero_lt_one, fun A ↦ ⟨A, ∅, disjoint_empty_right A, union_empty A, ?_, ?_⟩⟩
  · have hle : addHigherEnergy s 2 A ≤ #A ^ (2 * s - 1) := by
      have h1 := addHigherEnergy_le_card_pow hs (by decide : 1 ≤ 2) A
      rwa [show s * 2 - 2 + 1 = 2 * s - 1 by omega] at h1
    have hexp : ((2 * s - 1 : ℕ) : ℝ) = (2 * s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    calc
      (addHigherEnergy s 2 A : ℝ) ≤ ((#A ^ (2 * s - 1) : ℕ) : ℝ) := by exact_mod_cast hle
      _ = 1 * (#A : ℝ) ^ ((2 * s : ℝ) - 1) := by
          rw [one_mul, Nat.cast_pow, ← Real.rpow_natCast, hexp]
  · rw [mulHigherEnergy_empty hs, Nat.cast_zero]
    positivity

/-- Unconditional `s = 1` base case: `LowEnergyDecompBound 1 1 1`. -/
theorem lowEnergyDecompBound_one : LowEnergyDecompBound 1 1 1 :=
  lowEnergyDecompBound_one_of_one_le le_rfl

private lemma image_intCast_filter_eq {A : Finset ℤ} {S : Finset ℝ}
    (hsub : S ⊆ A.image (Int.cast : ℤ → ℝ)) :
    ({a ∈ A | (a : ℝ) ∈ S} : Finset ℤ).image (Int.cast : ℤ → ℝ) = S := by
  ext x
  simp only [mem_image, mem_filter]
  refine ⟨fun ⟨_, ⟨_, haS⟩, hax⟩ ↦ hax ▸ haS, fun hxS ↦ ?_⟩
  obtain ⟨a, haA, rfl⟩ := mem_image.mp (hsub hxS)
  exact ⟨a, ⟨haA, hxS⟩, rfl⟩

/-- **Unconditional `s = 2` Balog–Wooley low-energy decomposition on `ℤ`**: there exists an
absolute constant `C > 0` satisfying `LowEnergyDecompBound 2 (1 + 1 / 25) C`. -/
theorem exists_lowEnergyDecompBound_two :
    ∃ C : ℝ, LowEnergyDecompBound 2 (1 + 1 / 25) C := by
  obtain ⟨C, hC_pos, hBW⟩ := balog_wooley_energy_decomp
  refine ⟨C, hC_pos, fun A ↦ ?_⟩
  let A_R : Finset ℝ := A.image (Int.cast : ℤ → ℝ)
  obtain ⟨B_R, C'_R, hdisj_R, hunion_R, hEB_R, hEC_R⟩ := hBW A_R
  let B : Finset ℤ := {a ∈ A | (a : ℝ) ∈ B_R}
  let C' : Finset ℤ := {a ∈ A | (a : ℝ) ∈ C'_R}
  have hB_img : B.image (Int.cast : ℤ → ℝ) = B_R :=
    image_intCast_filter_eq (subset_union_left.trans_eq hunion_R)
  have hC_img : C'.image (Int.cast : ℤ → ℝ) = C'_R :=
    image_intCast_filter_eq (subset_union_right.trans_eq hunion_R)
  have hdisj : Disjoint B C' := by
    rw [disjoint_left]
    intro a haB haC
    exact disjoint_left.mp hdisj_R (mem_filter.mp haB).2 (mem_filter.mp haC).2
  have hunion : B ∪ C' = A := by
    ext a
    simp only [B, C', mem_union, mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun haA ↦ ?_⟩
    have haR : (a : ℝ) ∈ B_R ∪ C'_R := hunion_R.symm ▸ mem_image_of_mem _ haA
    exact (mem_union.mp haR).imp (fun h ↦ ⟨haA, h⟩) (fun h ↦ ⟨haA, h⟩)
  have hcard_A : #A_R = #A := card_image_of_injective A Int.cast_injective
  have hcard_C : #C'_R = #C' := by
    rw [← hC_img, card_image_of_injective C' Int.cast_injective]
  have hEB_eq : addHigherEnergy 2 2 B = E[B_R] := by
    have hinj := addHigherEnergy_image_of_injective
      (f := (Int.castRingHom ℝ).toAddMonoidHom) Int.cast_injective 2 2 B
    change addHigherEnergy 2 2 (B.image (Int.cast : ℤ → ℝ)) = addHigherEnergy 2 2 B at hinj
    rw [← hinj, hB_img, addHigherEnergy_two_two_eq_addEnergy]
  have hEC_eq : mulHigherEnergy 2 2 C' = Eₘ[C'_R] := by
    have hinj := mulHigherEnergy_image_of_injective
      (f := (Int.castRingHom ℝ).toMonoidHom) Int.cast_injective 2 2 C'
    change mulHigherEnergy 2 2 (C'.image (Int.cast : ℤ → ℝ)) = mulHigherEnergy 2 2 C' at hinj
    rw [← hinj, hC_img, mulHigherEnergy_two_two_eq_mulEnergy]
  have hexp : (2 * (2 : ℕ) : ℝ) - (1 + 1 / 25) = (3 : ℝ) - 1 / 25 := by norm_num
  refine ⟨B, C', hdisj, hunion, ?_, ?_⟩
  · rw [hEB_eq, hexp, ← hcard_A]
    exact hEB_R
  · rw [hEC_eq, hexp, ← hcard_C]
    exact hEC_R

/-- **Sharpness impossibility for `η > s`**: for every `s : ℕ` and `s < η`, no constant `C`
satisfies `LowEnergyDecompBound s η C` (since diagonal tuples force `E_{s,2}(B) ≥ |B|^s` and
`M_{s,2}(C') ≥ |C'|^s` while `max (|B|, |C'|) ≥ |A| / 2`). -/
theorem not_lowEnergyDecompBound_of_gt {s : ℕ} {η C : ℝ} (hη : (s : ℝ) < η) :
    ¬ LowEnergyDecompBound s η C := by
  intro hL
  set δ : ℝ := η - (s : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hη
  set M_bound : ℝ := max (C * (2 : ℝ) ^ s) (C * (2 : ℝ) ^ δ)
  -- Step 1: Choose `N ≥ 2` with `N ^ δ > max (C * 2 ^ s, C * 2 ^ δ)` and partition `range N`.
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ δ) atTop atTop :=
    (_root_.tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN_gt, hN2⟩ :=
    ((htend.eventually_gt_atTop M_bound).and (eventually_ge_atTop 2)).exists
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hN2
  let A : Finset ℤ := (Finset.range N).map ⟨Nat.cast, Nat.cast_injective⟩
  have hcard_A : #A = N := by simp [A]
  obtain ⟨B, C', hdisj, hunion, hEB, hEC⟩ := hL.exists_partition A
  have hsum_card : (#B : ℝ) + (#C' : ℝ) = (N : ℝ) := by
    have hnat : #B + #C' = N := by
      rw [← card_union_of_disjoint hdisj, hunion, hcard_A]
    exact_mod_cast hnat
  -- Step 2: Derive a contradiction from whichever half (`B` or `C'`) has size at least `N / 2`.
  rcases le_total ((N : ℝ) / 2) (#B : ℝ) with hB_half | hB_lt
  · have hEB_lb : ((N : ℝ) / 2) ^ s ≤ (addHigherEnergy s 2 B : ℝ) := by
      calc
        ((N : ℝ) / 2) ^ s ≤ (#B : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hB_half s
        _ ≤ (addHigherEnergy s 2 B : ℝ) := by
            exact_mod_cast card_pow_le_addHigherEnergy (by decide : 1 ≤ 2) B
    rw [hcard_A] at hEB
    have hN_split : (N : ℝ) ^ (s : ℝ) = (N : ℝ) ^ δ * (N : ℝ) ^ ((2 * s : ℝ) - η) := by
      rw [← Real.rpow_add hN_pos]
      congr 1
      dsimp [δ]
      ring
    have hmul : (N : ℝ) ^ δ * (N : ℝ) ^ ((2 * s : ℝ) - η) ≤
        C * (2 : ℝ) ^ s * (N : ℝ) ^ ((2 * s : ℝ) - η) := by
      rw [← hN_split, Real.rpow_natCast]
      have h1 := mul_le_mul_of_nonneg_right (hEB_lb.trans hEB)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s)
      calc
        (N : ℝ) ^ s = ((N : ℝ) / 2) ^ s * (2 : ℝ) ^ s := by
          rw [div_pow, div_mul_cancel₀ _ (by positivity)]
        _ ≤ C * (N : ℝ) ^ ((2 * s : ℝ) - η) * (2 : ℝ) ^ s := h1
        _ = C * (2 : ℝ) ^ s * (N : ℝ) ^ ((2 * s : ℝ) - η) := by ring
    have hNδ_le : (N : ℝ) ^ δ ≤ C * (2 : ℝ) ^ s :=
      le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hN_pos _)
    exact absurd hNδ_le
      (not_le_of_gt ((le_max_left (C * (2 : ℝ) ^ s) (C * (2 : ℝ) ^ δ)).trans_lt hN_gt))
  · have hC_half : (N : ℝ) / 2 ≤ (#C' : ℝ) := by linarith [hsum_card]
    have hC'_pos : (0 : ℝ) < (#C' : ℝ) := by
      have : (0 : ℝ) < (N : ℝ) / 2 := by positivity
      linarith
    have hC'_split : (#C' : ℝ) ^ (s : ℝ) = (#C' : ℝ) ^ δ * (#C' : ℝ) ^ ((2 * s : ℝ) - η) := by
      rw [← Real.rpow_add hC'_pos]
      congr 1
      dsimp [δ]
      ring
    have hEC_lb : (#C' : ℝ) ^ δ * (#C' : ℝ) ^ ((2 * s : ℝ) - η) ≤
        C * (#C' : ℝ) ^ ((2 * s : ℝ) - η) := by
      rw [← hC'_split, Real.rpow_natCast]
      have h1 : (#C' : ℝ) ^ s ≤ (mulHigherEnergy s 2 C' : ℝ) := by
        exact_mod_cast card_pow_le_mulHigherEnergy (by decide : 1 ≤ 2) C'
      exact h1.trans hEC
    have hC'δ_le : (#C' : ℝ) ^ δ ≤ C :=
      le_of_mul_le_mul_right hEC_lb (Real.rpow_pos_of_pos hC'_pos _)
    have hNδ_le : (N : ℝ) ^ δ ≤ C * (2 : ℝ) ^ δ := by
      calc
        (N : ℝ) ^ δ = ((N : ℝ) / 2 * 2) ^ δ := by rw [div_mul_cancel₀ _ (by norm_num)]
        _ = ((N : ℝ) / 2) ^ δ * (2 : ℝ) ^ δ := Real.mul_rpow (by positivity) (by norm_num)
        _ ≤ (#C' : ℝ) ^ δ * (2 : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hC_half hδ.le)
              (by positivity)
        _ ≤ C * (2 : ℝ) ^ δ := mul_le_mul_of_nonneg_right hC'δ_le (by positivity)
    exact absurd hNδ_le
      (not_le_of_gt ((le_max_right (C * (2 : ℝ) ^ s) (C * (2 : ℝ) ^ δ)).trans_lt hN_gt))

/-- Every valid `PaperLib.Finset.LowEnergyDecompBound s η C` satisfies `η ≤ s`. -/
theorem LowEnergyDecompBound.exp_le {s : ℕ} {η C : ℝ}
    (hL : LowEnergyDecompBound s η C) : η ≤ s := by
  by_contra! hgt
  exact not_lowEnergyDecompBound_of_gt hgt hL

/-- Positive-parameter refutation of `PaperLib.Finset.MudgalLowEnergyDecomp D`: for every `16 ≤ D`,
`¬ MudgalLowEnergyDecomp D` (witnessed at `s = 16`, where the iterated-logarithm factor exceeds
`1`, forcing `η > 16`). -/
theorem not_mudgalLowEnergyDecomp_of_sixteen_le {D : ℝ} (hD : 16 ≤ D) :
    ¬ MudgalLowEnergyDecomp D := by
  intro hM
  obtain ⟨η, C, hη, hL⟩ := hM.2 16 le_rfl
  have hr : 1 < (Real.log (Real.log (16 : ℕ)) / Real.log (Real.log (Real.log (16 : ℕ)))) ^
      ((1 : ℝ) / 2) :=
    PaperLib.Real.one_lt_log_log_div_log_log_log_rpow_of_sixteen_le le_rfl
  have h16_lt : (16 : ℝ) < η := by nlinarith
  exact not_lowEnergyDecompBound_of_gt h16_lt hL

end BaseCasesAndSharpness

/-! ### Sum–Product Consequences of Low-Energy Decompositions -/

section SumProduct

/-- **Cauchy–Schwarz sum–product bound from a low-energy decomposition** on nonempty finite subsets
of `ℤ` for `0 ≤ η`. (For `η = 0` and `1 ≤ s`, `A.Nonempty` guards Mathlib's convention
`(0 : ℝ) ^ (0 : ℝ) = 1` against empty `s`-fold sumsets and product sets.) -/
theorem card_sumset_add_card_prodset_ge_of_lowEnergyDecompBound_nonempty
    {s : ℕ} {η C : ℝ} (hη : 0 ≤ η) (hL : LowEnergyDecompBound s η C)
    {A : Finset ℤ} (hA : A.Nonempty) :
    ((1 : ℝ) / (C * 2 ^ (2 * s))) * (#A : ℝ) ^ η ≤
      (#((Fintype.piFinset fun _ : Fin s ↦ A).image fun f ↦ ∑ i, f i) : ℝ) +
        (#((Fintype.piFinset fun _ : Fin s ↦ A).image fun f ↦ ∏ i, f i) : ℝ) := by
  have hC : 0 < C := hL.pos
  have hη_le_s : η ≤ (s : ℝ) := hL.exp_le
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  obtain ⟨B, C', hdisj, hunion, hEB, hEC⟩ := hL.exists_partition A
  have hBA : B ⊆ A := hunion ▸ subset_union_left
  have hCA : C' ⊆ A := hunion ▸ subset_union_right
  have hsum_card : (#B : ℝ) + (#C' : ℝ) = (#A : ℝ) := by
    exact_mod_cast (card_union_of_disjoint hdisj).symm.trans (congrArg card hunion)
  let sumA := (Fintype.piFinset fun _ : Fin s ↦ A).image fun f ↦ ∑ i, f i
  let prodA := (Fintype.piFinset fun _ : Fin s ↦ A).image fun f ↦ ∏ i, f i
  -- Step 1: Split on whichever part (`B` or `C'`) captures at least half of `A`.
  rcases le_total ((#A : ℝ) / 2) (#B : ℝ) with hB_half | hB_lt
  · -- Step 2a: Additive branch via Cauchy–Schwarz on `s`-fold sums of `B`.
    have hsumB_le : #((Fintype.piFinset fun _ : Fin s ↦ B).image fun f ↦ ∑ i, f i) ≤ #sumA :=
      card_le_card (image_subset_image fun f hf ↦
        Fintype.mem_piFinset.mpr fun i ↦ hBA (Fintype.mem_piFinset.mp hf i))
    have hcs : (#B : ℝ) ^ (2 * s) ≤ (#sumA : ℝ) * (addHigherEnergy s 2 B : ℝ) := by
      have h1 : #B ^ (2 * s) ≤ #sumA * addHigherEnergy s 2 B :=
        (card_pow_le_card_image_add_addHigherEnergy s B).trans
          (Nat.mul_le_mul_right _ hsumB_le)
      exact_mod_cast h1
    have hchain : ((#A : ℝ) / 2) ^ (2 * s) ≤
        (#sumA : ℝ) * (C * (#A : ℝ) ^ ((2 * s : ℝ) - η)) := by
      calc
        ((#A : ℝ) / 2) ^ (2 * s) ≤ (#B : ℝ) ^ (2 * s) :=
          pow_le_pow_left₀ (by positivity) hB_half (2 * s)
        _ ≤ (#sumA : ℝ) * (addHigherEnergy s 2 B : ℝ) := hcs
        _ ≤ (#sumA : ℝ) * (C * (#A : ℝ) ^ ((2 * s : ℝ) - η)) :=
          mul_le_mul_of_nonneg_left hEB (Nat.cast_nonneg _)
    have hA_split : (#A : ℝ) ^ (2 * s) = (#A : ℝ) ^ ((2 * s : ℝ) - η) * (#A : ℝ) ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hA_pos]
      push_cast
      ring_nf
    have hdiv : ((1 : ℝ) / (C * 2 ^ (2 * s))) * (#A : ℝ) ^ η ≤ (#sumA : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right hchain (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * s))
      rw [div_pow, div_mul_cancel₀ _ (by positivity), hA_split] at h2
      have h3 : (#A : ℝ) ^ ((2 * s : ℝ) - η) * ((1 * (#A : ℝ) ^ η)) ≤
          (#A : ℝ) ^ ((2 * s : ℝ) - η) * ((#sumA : ℝ) * (C * 2 ^ (2 * s))) := by
        linarith
      exact le_of_mul_le_mul_left h3 (Real.rpow_pos_of_pos hA_pos _)
    exact hdiv.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · -- Step 2b: Multiplicative branch via Cauchy–Schwarz on `s`-fold products of `C'`.
    have hC_half : (#A : ℝ) / 2 ≤ (#C' : ℝ) := by linarith [hsum_card]
    have hC'_pos : (0 : ℝ) < (#C' : ℝ) := by linarith
    have hprodC_le : #((Fintype.piFinset fun _ : Fin s ↦ C').image fun f ↦ ∏ i, f i) ≤ #prodA :=
      card_le_card (image_subset_image fun f hf ↦
        Fintype.mem_piFinset.mpr fun i ↦ hCA (Fintype.mem_piFinset.mp hf i))
    have hcs : (#C' : ℝ) ^ (2 * s) ≤ (#prodA : ℝ) * (mulHigherEnergy s 2 C' : ℝ) := by
      have h1 : #C' ^ (2 * s) ≤ #prodA * mulHigherEnergy s 2 C' :=
        (card_pow_le_card_image_mul_mulHigherEnergy s C').trans
          (Nat.mul_le_mul_right _ hprodC_le)
      exact_mod_cast h1
    have hC'_split : (#C' : ℝ) ^ (2 * s) = (#C' : ℝ) ^ ((2 * s : ℝ) - η) * (#C' : ℝ) ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hC'_pos]
      push_cast
      ring_nf
    have hC'η_le : (#C' : ℝ) ^ η ≤ (#prodA : ℝ) * C := by
      have h1 : (#C' : ℝ) ^ ((2 * s : ℝ) - η) * (#C' : ℝ) ^ η ≤
          (#C' : ℝ) ^ ((2 * s : ℝ) - η) * ((#prodA : ℝ) * C) := by
        have hstep := hcs.trans (mul_le_mul_of_nonneg_left hEC (Nat.cast_nonneg _))
        rw [hC'_split] at hstep
        linarith
      exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos hC'_pos _)
    have h2pow : (2 : ℝ) ^ η ≤ (2 : ℝ) ^ (2 * s) := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 * s)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      linarith [hη_le_s]
    have hAη_le : (#A : ℝ) ^ η ≤ (#prodA : ℝ) * (C * 2 ^ (2 * s)) := by
      calc
        (#A : ℝ) ^ η = ((#A : ℝ) / 2 * 2) ^ η := by rw [div_mul_cancel₀ _ (by norm_num)]
        _ = ((#A : ℝ) / 2) ^ η * (2 : ℝ) ^ η := Real.mul_rpow (by positivity) (by norm_num)
        _ ≤ (#C' : ℝ) ^ η * (2 : ℝ) ^ (2 * s) :=
            mul_le_mul (Real.rpow_le_rpow (by positivity) hC_half hη) h2pow
              (by positivity) (by positivity)
        _ ≤ ((#prodA : ℝ) * C) * (2 : ℝ) ^ (2 * s) :=
            mul_le_mul_of_nonneg_right hC'η_le (by positivity)
        _ = (#prodA : ℝ) * (C * 2 ^ (2 * s)) := by ring
    have hdiv : ((1 : ℝ) / (C * 2 ^ (2 * s))) * (#A : ℝ) ^ η ≤ (#prodA : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
      exact hAη_le
    exact hdiv.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- **Cauchy–Schwarz sum–product bound from a low-energy decomposition** for `0 < η`,
valid unconditionally for every `A : Finset ℤ` (including `A = ∅`). -/
theorem card_sumset_add_card_prodset_ge_of_lowEnergyDecompBound
    {s : ℕ} {η C : ℝ} (hη : 0 < η) (hL : LowEnergyDecompBound s η C)
    (A : Finset ℤ) :
    ((1 : ℝ) / (C * 2 ^ (2 * s))) * (#A : ℝ) ^ η ≤
      (#((Fintype.piFinset fun _ : Fin s ↦ A).image fun f ↦ ∑ i, f i) : ℝ) +
        (#((Fintype.piFinset fun _ : Fin s ↦ A).image fun f ↦ ∏ i, f i) : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [card_empty, Nat.cast_zero, Real.zero_rpow hη.ne', mul_zero]
    positivity
  · exact card_sumset_add_card_prodset_ge_of_lowEnergyDecompBound_nonempty hη.le hL hA

/-- **Many-fold sum–product consequence of `PaperLib.Finset.MudgalLowEnergyDecomp D`**: for every
`16 ≤ s`, there exist `η` and `c > 0` with `D * (log (log s) / log (log (log s))) ^ (1 / 2) ≤ η`
such that `c * |A|^η ≤ |sA| + |A^{(s)}|` for every finite subset `A ⊆ ℤ`. -/
theorem exists_sum_product_of_mudgalLowEnergyDecomp {D : ℝ} (hM : MudgalLowEnergyDecomp D)
    {s : ℕ} (hs : 16 ≤ s) :
    ∃ η c : ℝ,
      D * (Real.log (Real.log s) / Real.log (Real.log (Real.log s))) ^ ((1 : ℝ) / 2) ≤ η ∧
      0 < c ∧
      ∀ A : Finset ℤ,
        c * (#A : ℝ) ^ η ≤
          (#((Fintype.piFinset fun _ : Fin s ↦ A).image fun f ↦ ∑ i, f i) : ℝ) +
            (#((Fintype.piFinset fun _ : Fin s ↦ A).image fun f ↦ ∏ i, f i) : ℝ) := by
  obtain ⟨η, C, hη_lb, hL⟩ := hM.2 s hs
  have hD : 0 < D := hM.pos
  have hr : 1 < (Real.log (Real.log s) / Real.log (Real.log (Real.log s))) ^ ((1 : ℝ) / 2) :=
    PaperLib.Real.one_lt_log_log_div_log_log_log_rpow_of_sixteen_le hs
  have hη_pos : 0 < η := lt_of_lt_of_le (mul_pos hD (zero_lt_one.trans hr)) hη_lb
  have hC : 0 < C := hL.pos
  refine ⟨η, (1 : ℝ) / (C * 2 ^ (2 * s)), hη_lb, by positivity, fun A ↦ ?_⟩
  exact card_sumset_add_card_prodset_ge_of_lowEnergyDecompBound hη_pos hL A

/-- **Unconditional `s = 2` sum–product corollary on `ℤ`** with exponent `1 + 1 / 25`, deduced from
the Balog–Wooley low-energy decomposition. -/
theorem exists_sum_product_two :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ,
        c * (#A : ℝ) ^ ((1 : ℝ) + 1 / 25) ≤
          (#((Fintype.piFinset fun _ : Fin 2 ↦ A).image fun f ↦ ∑ i, f i) : ℝ) +
            (#((Fintype.piFinset fun _ : Fin 2 ↦ A).image fun f ↦ ∏ i, f i) : ℝ) := by
  obtain ⟨C, hL⟩ := exists_lowEnergyDecompBound_two
  have hC : 0 < C := hL.pos
  refine ⟨(1 : ℝ) / (C * 2 ^ (2 * 2)), by positivity, fun A ↦ ?_⟩
  exact card_sumset_add_card_prodset_ge_of_lowEnergyDecompBound (by norm_num) hL A

end SumProduct

end PaperLib.Finset
