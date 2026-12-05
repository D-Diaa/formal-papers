/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralOperator.Multiplier
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Order

import PaperLib.Analysis.InvariantSubspace.Lomonosov
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Closed Lattice Ideals on `Lᵖ(μ)` and de Pagter's Theorem

This module develops the theory of closed lattice ideals and ideal-irreducible positive operators
on real `Lᵖ(μ)` spaces and proves **de Pagter's theorem** (1986) under standard Lean axioms via
Lomonosov's Lemma
(`Subalgebra.IsTransitive.exists_mul_apply_eq_self_of_isCompactOperator`):

1. **Closed lattice ideals on `Lp ℝ p μ`**: for any measurable set `A`, the range of
   `Lp.mulOp (TauCeti.linftyIndicator μ A hA)` is a closed lattice ideal consisting of all
   functions vanishing almost everywhere outside `A`. Conversely, when `μ` is sigma-finite and
   `1 ≤ p < ∞`, every closed lattice ideal `J : Submodule ℝ (Lp ℝ p μ)` has this form.
2. **Ideal-irreducibility**: a bounded operator `T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` is ideal-irreducible
   (`MeasureTheory.Lp.IsIdealIrreducible`) if `T` is positive and has no proper nonzero closed
   `T`-invariant lattice ideal. When `μ` is sigma-finite and `1 ≤ p < ∞`, this is equivalent to
   positivity of `T` together with `Lp.mulOp (1_{Aᶜ}) ∘L T ∘L Lp.mulOp (1_A) ≠ 0` for every
   measurable split `0 < μ A`, `0 < μ Aᶜ`. Existence of such a measurable split is equivalent to
   `2 ≤ Module.rank ℝ (Lp ℝ p μ)` and to
   `¬ Subsingleton (Lp ℝ p μ) ∧ Module.finrank ℝ (Lp ℝ p μ) ≠ 1`.
3. **de Pagter's theorem**: every nonzero compact ideal-irreducible positive operator on
   `Lp ℝ p μ` (`1 ≤ p ≤ ∞`) has strictly positive Gelfand spectral radius `0 < gelfandRadius T`.
   Whenever `μ` is sigma-finite and admits a measurable split (equivalently `Lp ℝ p μ` is neither
   trivial nor one-dimensional), every compact ideal-irreducible positive operator is automatically
   nonzero and hence satisfies `0 < gelfandRadius T`.
4. **Concrete witnesses**: positive witness via `[[0, 1], [1, 0]]` on `Lp ℝ 2 Measure.count` on
   `Fin 2`, reducible witnesses (`[[1, 0], [0, 0]]` and nilpotent `[[0, 1], [0, 0]]`) on `Fin 2`,
   and the one-dimensional sharpness witness `T = 0` on `Fin 1`.

## Main declarations

* Closed lattice ideals on `Lp ℝ p μ`:
  - `MeasureTheory.Lp.mem_range_mulOp_linftyIndicator_iff`
  - `MeasureTheory.Lp.mem_range_mulOp_linftyIndicator_iff_mulOp_compl_eq_zero`
  - `MeasureTheory.Lp.isClosed_range_mulOp_linftyIndicator`
  - `MeasureTheory.Lp.isLatticeIdeal_range_mulOp_linftyIndicator`
  - `MeasureTheory.Lp.range_mulOp_linftyIndicator_eq_bot_iff`
  - `MeasureTheory.Lp.range_mulOp_linftyIndicator_eq_top_iff`
  - `MeasureTheory.Lp.exists_measurableSet_eq_range_mulOp_of_isClosed_isLatticeIdeal`
  - `MeasureTheory.Lp.isClosed_and_isLatticeIdeal_iff_exists_measurableSet`
* Ideal-irreducible operators and dimension equivalences:
  - `MeasureTheory.Lp.IsIdealIrreducible`, `MeasureTheory.Lp.isIdealIrreducible_def`,
    `MeasureTheory.Lp.isIdealIrreducible_iff`,
    `MeasureTheory.Lp.IsIdealIrreducible.isPositiveLinearMap`,
    `MeasureTheory.Lp.IsIdealIrreducible.monotone`,
    `MeasureTheory.Lp.IsIdealIrreducible.eq_bot_or_eq_top`
  - `MeasureTheory.Lp.mapsTo_range_mulOp_linftyIndicator_iff`
  - `MeasureTheory.Lp.isIdealIrreducible_iff_forall_indicator`
  - `MeasureTheory.Lp.exists_measurableSet_split_iff_two_le_rank`
  - `MeasureTheory.Lp.exists_measurableSet_split_iff_finrank_ne_one`
  - `MeasureTheory.Lp.IsIdealIrreducible.ne_zero`
  - `MeasureTheory.Lp.IsIdealIrreducible.ne_zero_of_finrank_ne_one`
* de Pagter's theorem:
  - `MeasureTheory.Lp.gelfandRadius_pos_of_isIdealIrreducible_of_ne_zero`
  - `MeasureTheory.Lp.gelfandRadius_pos_of_isIdealIrreducible`
  - `MeasureTheory.Lp.gelfandRadius_pos_of_isIdealIrreducible_of_finrank_ne_one`
  - `MeasureTheory.Lp.gelfandRadius_pos_or_atom_and_eq_zero`
* Concrete witnesses:
  - `MeasureTheory.Lp.witness_dePagter_swap_finTwo`
  - `MeasureTheory.Lp.witness_not_isIdealIrreducible_proj_finTwo`
  - `MeasureTheory.Lp.witness_reducible_nilpotent_finTwo`
  - `MeasureTheory.Lp.witness_zero_isIdealIrreducible_finOne`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Polynomial

namespace MeasureTheory.Lp

/-! ### Part 1: Closed lattice ideals on `Lp ℝ p μ` -/

section ClosedLatticeIdeals

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma indicatorConstLp_one_ne_zero {B : Set Ω} (hB : MeasurableSet B)
    (hμB_pos : 0 < μ B) (hμB_top : μ B < ∞) :
    indicatorConstLp p hB hμB_top.ne (1 : ℝ) ≠ 0 := by
  intro h0
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hnorm := norm_indicatorConstLp' (p := p) (hs := hB) (hμs := hμB_top.ne) (c := (1 : ℝ))
    hp0 hμB_pos.ne'
  rw [h0, norm_zero, norm_one, one_mul] at hnorm
  have hpos : 0 < (μ.real B) ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hμB_pos.ne' hμB_top.ne) _
  linarith

/-- Membership in the range of `Lp.mulOp (TauCeti.linftyIndicator μ A hA)` is equivalent to
vanishing almost everywhere outside `A`. -/
theorem mem_range_mulOp_linftyIndicator_iff {A : Set Ω} (hA : MeasurableSet A) (f : Lp ℝ p μ) :
    f ∈ LinearMap.range (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap ↔
      ∀ᵐ x ∂μ, x ∉ A → f x = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    filter_upwards [Lp.coeFn_mulOp (TauCeti.linftyIndicator μ A hA) g,
      TauCeti.coeFn_linftyIndicator (μ := μ) hA] with x hx hAx hnotA
    change (Lp.mulOp (TauCeti.linftyIndicator μ A hA) g : Ω → ℝ) x = 0
    rw [hx, hAx, Set.indicator_of_notMem hnotA, zero_smul]
  · intro hf
    refine ⟨f, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_mulOp (TauCeti.linftyIndicator μ A hA) f,
      TauCeti.coeFn_linftyIndicator (μ := μ) hA, hf] with x hx hAx hfx
    change (Lp.mulOp (TauCeti.linftyIndicator μ A hA) f : Ω → ℝ) x = f x
    rw [hx, hAx]
    by_cases hxA : x ∈ A
    · simp [hxA]
    · simp [hxA, hfx hxA]

/-- Membership in the indicator ideal of `A` is equivalent to annihilation by multiplication by the
indicator of `Aᶜ`. -/
theorem mem_range_mulOp_linftyIndicator_iff_mulOp_compl_eq_zero {A : Set Ω} (hA : MeasurableSet A)
    (f : Lp ℝ p μ) :
    f ∈ LinearMap.range (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap ↔
      Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ Aᶜ hA.compl) f = 0 := by
  rw [mem_range_mulOp_linftyIndicator_iff hA, Lp.ext_iff]
  constructor
  · intro hf
    filter_upwards [Lp.coeFn_mulOp (TauCeti.linftyIndicator μ Aᶜ hA.compl) f,
      TauCeti.coeFn_linftyIndicator (μ := μ) hA.compl, Lp.coeFn_zero ℝ p μ, hf]
      with x hx hAx h0 hfx
    rw [hx, hAx, h0, Pi.zero_apply]
    by_cases hxA : x ∈ A <;> simp [hxA, hfx]
  · intro h0
    filter_upwards [h0, Lp.coeFn_mulOp (TauCeti.linftyIndicator μ Aᶜ hA.compl) f,
      TauCeti.coeFn_linftyIndicator (μ := μ) hA.compl, Lp.coeFn_zero ℝ p μ]
      with x hx0 hmul hAx hzero hnotA
    rw [hmul, hAx, Set.indicator_of_mem hnotA, Pi.one_apply, one_smul, hzero, Pi.zero_apply] at hx0
    exact hx0

/-- For every measurable set `A`, the indicator ideal `range (mulOp 1_A)` is closed in
`Lp ℝ p μ`. -/
theorem isClosed_range_mulOp_linftyIndicator {A : Set Ω} (hA : MeasurableSet A) :
    IsClosed (LinearMap.range
      (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap :
      Set (Lp ℝ p μ)) := by
  have heq : (LinearMap.range
      (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap :
      Set (Lp ℝ p μ)) =
      (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ Aᶜ hA.compl)) ⁻¹' {0} := by
    ext f; exact mem_range_mulOp_linftyIndicator_iff_mulOp_compl_eq_zero hA f
  rw [heq]
  exact isClosed_singleton.preimage
    (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ Aᶜ hA.compl)).continuous

/-- For every measurable set `A`, the indicator ideal `range (mulOp 1_A)` is a lattice ideal in
`Lp ℝ p μ`. -/
theorem isLatticeIdeal_range_mulOp_linftyIndicator {A : Set Ω} (hA : MeasurableSet A) :
    IsLatticeIdeal (LinearMap.range
      (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap) := by
  refine (isLatticeIdeal_iff _).mpr fun f g hg hfg ↦ ?_
  rw [mem_range_mulOp_linftyIndicator_iff hA] at hg ⊢
  rw [← Lp.coeFn_le] at hfg
  filter_upwards [hg, hfg, Lp.coeFn_abs f, Lp.coeFn_abs g] with x hgx hle hfa hga hnotA
  rw [hfa, hga, hgx hnotA, abs_zero] at hle
  exact abs_nonpos_iff.mp hle

/-- On a sigma-finite measure space, the indicator ideal of `A` is `⊥` if and only if `μ A = 0`. -/
theorem range_mulOp_linftyIndicator_eq_bot_iff [SigmaFinite μ] {A : Set Ω} (hA : MeasurableSet A) :
    LinearMap.range (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap = ⊥ ↔
      μ A = 0 := by
  constructor
  · intro hbot
    by_contra hμA
    obtain ⟨B, hB, hBA, hμB_pos, hμB_top⟩ :=
      Measure.exists_subset_measure_lt_top hA (pos_iff_ne_zero.mpr hμA)
    have hf_mem : indicatorConstLp p hB hμB_top.ne (1 : ℝ) ∈ LinearMap.range
        (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap := by
      rw [mem_range_mulOp_linftyIndicator_iff hA]
      filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hB) (hμs := hμB_top.ne) (c := (1 : ℝ))]
        with x hx hnotA
      rw [hx, Set.indicator_of_notMem fun hxB ↦ hnotA (hBA hxB)]
    rw [hbot, Submodule.mem_bot] at hf_mem
    exact indicatorConstLp_one_ne_zero (p := p) hB hμB_pos hμB_top hf_mem
  · intro hμA
    rw [TauCeti.linftyIndicator_of_measure_eq_zero hA hμA, Lp.mulOp_zero]
    simp

/-- On a sigma-finite measure space, the indicator ideal of `A` is `⊤` if and only if
`μ Aᶜ = 0`. -/
theorem range_mulOp_linftyIndicator_eq_top_iff [SigmaFinite μ] {A : Set Ω} (hA : MeasurableSet A) :
    LinearMap.range (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap = ⊤ ↔
      μ Aᶜ = 0 := by
  constructor
  · intro htop
    by_contra hμAc
    obtain ⟨B, hB, hBAc, hμB_pos, hμB_top⟩ :=
      Measure.exists_subset_measure_lt_top hA.compl (pos_iff_ne_zero.mpr hμAc)
    have hf_mem : indicatorConstLp p hB hμB_top.ne (1 : ℝ) ∈ LinearMap.range
        (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap := by
      simp [htop]
    rw [mem_range_mulOp_linftyIndicator_iff hA] at hf_mem
    refine indicatorConstLp_one_ne_zero (p := p) hB hμB_pos hμB_top (Lp.ext ?_)
    filter_upwards [hf_mem,
      indicatorConstLp_coeFn (p := p) (hs := hB) (hμs := hμB_top.ne) (c := (1 : ℝ)),
      Lp.coeFn_zero ℝ p μ] with x hfx hx h0
    rw [h0, Pi.zero_apply]
    by_cases hxB : x ∈ B
    · exact hfx (hBAc hxB)
    · rw [hx, Set.indicator_of_notMem hxB]
  · intro hμAc
    rw [Submodule.eq_top_iff']
    intro f
    rw [mem_range_mulOp_linftyIndicator_iff hA]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμAc] with x hx hnotA
    exact absurd hnotA hx

/-- Helper: if `f ∈ J` for a closed lattice ideal `J` in `Lp ℝ p μ` (`1 ≤ p < ∞`), then every
nonnegative `h : Lp ℝ p μ` vanishing almost everywhere wherever `f` vanishes belongs to `J`. -/
private lemma mem_of_nonneg_of_ae_zero_imp {J : Submodule ℝ (Lp ℝ p μ)}
    (hJ_closed : IsClosed (J : Set (Lp ℝ p μ))) (hJ_ideal : IsLatticeIdeal J) (hp : p ≠ ∞)
    {f h : Lp ℝ p μ} (hf : f ∈ J) (hh0 : 0 ≤ h) (hsupp : ∀ᵐ x ∂μ, f x = 0 → h x = 0) :
    h ∈ J := by
  let u : ℕ → Lp ℝ p μ := fun n ↦ h ⊓ ((n : ℝ) • |f|)
  have hu_mem : ∀ n : ℕ, u n ∈ J := fun n ↦
    ((isLatticeIdeal_iff_abs_mem_and_orderInterval J).mp hJ_ideal).2
      (u n) ((n : ℝ) • |f|) (le_inf hh0 (smul_nonneg (Nat.cast_nonneg n) (abs_nonneg f)))
      inf_le_right (J.smul_mem (n : ℝ) (hJ_ideal.abs_mem hf))
  have h_ae_u : ∀ n : ℕ, (u n : Ω → ℝ) =ᵐ[μ] fun x ↦ min (h x) ((n : ℝ) * |f x|) := fun n ↦ by
    filter_upwards [Lp.coeFn_inf h ((n : ℝ) • |f|), Lp.coeFn_smul (n : ℝ) |f|,
      Lp.coeFn_abs f] with x h1 h2 h3
    rw [h1, Pi.inf_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
  have h_tendsto_ae : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (u n : Ω → ℝ) x) atTop (𝓝 (h x)) := by
    filter_upwards [ae_all_iff.mpr h_ae_u, (Lp.coeFn_nonneg h).mpr hh0, hsupp]
      with x hux hhx hsuppx
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (h x / |f x|) + 1) fun n hn ↦ ?_
    rw [hux n]
    by_cases hfx : f x = 0
    · simp [hfx, hsuppx hfx]
    · have hfa : 0 < |f x| := abs_pos.mpr hfx
      have h1 : h x / |f x| ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (h x / |f x|) ≤ n))
      exact min_eq_left ((div_le_iff₀ hfa).mp h1)
  have h_dom : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μ, ‖(u n : Ω → ℝ) x - h x‖ₑ ≤ (1 : ℝ≥0) * ‖h x‖ₑ := by
    refine Eventually.of_forall fun n ↦ ?_
    filter_upwards [h_ae_u n, (Lp.coeFn_nonneg h).mpr hh0] with x hux hhx
    rw [hux, ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmin_ge : 0 ≤ min (h x) ((n : ℝ) * |f x|) :=
      le_min hhx (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _))
    rw [abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _)), abs_of_nonneg hhx]
    linarith
  have h_eLp := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp
    (Eventually.of_forall fun n ↦ Lp.aestronglyMeasurable (u n))
    (Lp.memLp h) h_dom h_tendsto_ae
  have h_norm : Tendsto (fun n : ℕ ↦ ‖u n - h‖) atTop (𝓝 0) := by
    have h_toReal : Tendsto (fun n : ℕ ↦ (eLpNorm ((u n : Ω → ℝ) - (h : Ω → ℝ)) p μ).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_eLp
    refine h_toReal.congr fun n ↦ ?_
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub (u n) h).symm)
  exact hJ_closed.mem_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr h_norm)
    (Eventually.of_forall hu_mem)

/-- Helper: construct a finite measure `ν` on `(Ω, μ)` with the exact same measurable null sets as
a sigma-finite measure `μ`. -/
private lemma exists_finiteMeasure_iff_null [SigmaFinite μ] :
    ∃ ν : Measure Ω, IsFiniteMeasure ν ∧
      ∀ {E : Set Ω}, MeasurableSet E → (ν E = 0 ↔ μ E = 0) := by
  let S : ℕ → Set Ω := spanningSets μ
  let c : ℕ → ℝ≥0∞ := fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ n * (1 + μ (S n))⁻¹
  let ν : Measure Ω := Measure.sum fun n ↦ c n • μ.restrict (S n)
  have hc_ne : ∀ n, c n ≠ 0 := fun n ↦ mul_ne_zero (pow_ne_zero n (by simp)) <|
    ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨by simp, (measure_spanningSets_lt_top μ n).ne⟩)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hle : (∑' n : ℕ, (c n • μ.restrict (S n)) Set.univ) ≤ ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n := by
      refine tsum_le_tsum fun n ↦ ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        c, mul_assoc]
      have hterm : (1 + μ (S n))⁻¹ * μ (S n) ≤ 1 := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact ENNReal.div_le_of_le_mul (by simp)
      simpa using mul_le_mul_right hterm ((2 : ℝ≥0∞)⁻¹ ^ n)
    refine hle.trans_lt ?_
    rw [ENNReal.tsum_geometric]
    have hlt : (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 := by
      have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
        ENNReal.sub_eq_of_eq_add (by simp) (by simpa [one_div] using (ENNReal.add_halves 1).symm)
      rw [hhalf, inv_inv]
    rw [hlt]
    exact ENNReal.ofNat_lt_top
  refine ⟨ν, hν_fin, fun {E} hE ↦ ?_⟩
  rw [Measure.sum_apply _ hE, tsum_eq_zero_iff]
  constructor
  · intro h
    have hEq : E = ⋃ n : ℕ, E ∩ S n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets μ, Set.inter_univ]
    rw [hEq]
    refine measure_iUnion_null fun n ↦ ?_
    have hn := h n
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hE] at hn
    exact (mul_eq_zero.mp hn).resolve_left (hc_ne n)
  · intro hμE n
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hE]
    rw [measure_mono_null Set.inter_subset_left hμE, mul_zero]

/-- **Characterization of closed lattice ideals on `Lp ℝ p μ` (`1 ≤ p < ∞`, `μ` sigma-finite)**:
every closed lattice ideal `J : Submodule ℝ (Lp ℝ p μ)` equals
`LinearMap.range (Lp.mulOp (TauCeti.linftyIndicator μ A hA)).toLinearMap` (equivalently
`{f | ∀ᵐ x ∂μ, x ∉ A → f x = 0}`) for some measurable set `A`. -/
theorem exists_measurableSet_eq_range_mulOp_of_isClosed_isLatticeIdeal [SigmaFinite μ]
    (hp : p ≠ ∞) {J : Submodule ℝ (Lp ℝ p μ)} (hJ_closed : IsClosed (J : Set (Lp ℝ p μ)))
    (hJ_ideal : IsLatticeIdeal J) :
    ∃ (A : Set Ω) (hA : MeasurableSet A),
      J = LinearMap.range
        (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap ∧
      (J : Set (Lp ℝ p μ)) = {f : Lp ℝ p μ | ∀ᵐ x ∂μ, x ∉ A → f x = 0} := by
  obtain ⟨ν, hν_fin, hν_null⟩ := exists_finiteMeasure_iff_null (μ := μ)
  let supp : Lp ℝ p μ → Set Ω := fun f ↦ {x | (Lp.aestronglyMeasurable f).mk f x ≠ 0}
  have hsupp_meas : ∀ f : Lp ℝ p μ, MeasurableSet (supp f) := fun f ↦
    ((Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable (measurableSet_singleton 0)).compl
  have hsupp_ae : ∀ f : Lp ℝ p μ, ∀ᵐ x ∂μ, x ∈ supp f ↔ f x ≠ 0 := fun f ↦ by
    filter_upwards [(Lp.aestronglyMeasurable f).ae_eq_mk] with x hx
    simp [supp, hx]
  let vals : Set ℝ := Set.range fun f : J ↦ ν.real (supp f.1)
  have hvals_ne : vals.Nonempty := ⟨ν.real (supp 0), ⟨⟨0, J.zero_mem⟩, rfl⟩⟩
  have hvals_bdd : BddAbove vals :=
    ⟨ν.real Set.univ, by rintro _ ⟨f, rfl⟩; exact measureReal_mono (Set.subset_univ _)⟩
  let α : ℝ := sSup vals
  have hex : ∀ n : ℕ, ∃ f : J, α - ((n : ℝ) + 1)⁻¹ < ν.real (supp f.1) := fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := exists_lt_of_lt_csSup hvals_ne (sub_lt_self α hpos)
    exact ⟨f, hf⟩
  choose fseq hfseq using hex
  let c : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n / (1 + ‖(fseq n : Lp ℝ p μ)‖)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by
    have : 0 < 1 + ‖(fseq n : Lp ℝ p μ)‖ := by positivity
    positivity
  let g : ℕ → Lp ℝ p μ := fun n ↦ c n • |(fseq n : Lp ℝ p μ)|
  have hg_mem : ∀ n, g n ∈ J := fun n ↦ J.smul_mem (c n) (hJ_ideal.abs_mem (fseq n).2)
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n ↦ smul_nonneg (hc_pos n).le (abs_nonneg _)
  have hg_norm : ∀ n, ‖g n‖ ≤ (2 : ℝ)⁻¹ ^ n := fun n ↦ by
    have habs_norm : ‖|(fseq n : Lp ℝ p μ)|‖ = ‖(fseq n : Lp ℝ p μ)‖ :=
      le_antisymm (HasSolidNorm.solid (abs_abs _).le) (HasSolidNorm.solid (abs_abs _).ge)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos n), habs_norm]
    have hden : 0 < 1 + ‖(fseq n : Lp ℝ p μ)‖ := by positivity
    have hfrac : ‖(fseq n : Lp ℝ p μ)‖ / (1 + ‖(fseq n : Lp ℝ p μ)‖) ≤ 1 := by
      rw [div_le_one hden]; linarith
    calc c n * ‖(fseq n : Lp ℝ p μ)‖
        = (2 : ℝ)⁻¹ ^ n * (‖(fseq n : Lp ℝ p μ)‖ / (1 + ‖(fseq n : Lp ℝ p μ)‖)) := by
          dsimp [c]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ n * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (2 : ℝ)⁻¹ ^ n := mul_one _
  have hg_sum : Summable g := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hg_norm
  let f₀ : Lp ℝ p μ := ∑' n, g n
  have hf₀_mem : f₀ ∈ J :=
    hJ_closed.mem_of_tendsto hg_sum.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ J.sum_mem fun n _ ↦ hg_mem n)
  have hf₀_nonneg : 0 ≤ f₀ :=
    (isClosed_Ici (a := (0 : Lp ℝ p μ))).mem_of_tendsto hg_sum.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun n _ ↦ hg_nonneg n)
  have hg_le_f₀ : ∀ k : ℕ, g k ≤ f₀ := fun k ↦ by
    have hsub : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, g n) - g k) atTop (𝓝 (f₀ - g k)) :=
      hg_sum.hasSum.tendsto_sum_nat.sub tendsto_const_nhds
    have h0 : 0 ≤ f₀ - g k := (isClosed_Ici (a := (0 : Lp ℝ p μ))).mem_of_tendsto hsub <|
      eventually_atTop.mpr ⟨k + 1, fun N hN ↦ sub_nonneg.mpr <|
        Finset.single_le_sum (fun n _ ↦ hg_nonneg n) (Finset.mem_range.mpr (Nat.lt_of_succ_le hN))⟩
    exact sub_nonneg.mp h0
  have hf₀_ge : ∀ k : ℕ, ν.real (supp (fseq k).1) ≤ ν.real (supp f₀) := fun k ↦ by
    have hdiff_null : μ (supp (fseq k).1 \ supp f₀) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(Lp.coeFn_le (g k) f₀).mpr (hg_le_f₀ k),
        Lp.coeFn_smul (c k) |(fseq k : Lp ℝ p μ)|, Lp.coeFn_abs (fseq k : Lp ℝ p μ),
        hsupp_ae (fseq k).1, hsupp_ae f₀] with x hle hsmul habs hsk hf0 hx
      have hgk_pos : 0 < g k x := by
        rw [hsmul, Pi.smul_apply, smul_eq_mul, habs]
        exact mul_pos (hc_pos k) (abs_pos.mpr (hsk.mp hx.1))
      exact hx.2 (hf0.mpr (hgk_pos.trans_le hle).ne')
    exact ENNReal.toReal_mono (measure_ne_top ν _) <| measure_mono_ae <| ae_subset.mpr
      ((hν_null ((hsupp_meas _).diff (hsupp_meas _))).mpr hdiff_null)
  have hf₀_val : ν.real (supp f₀) = α := by
    refine le_antisymm (le_csSup hvals_bdd ⟨⟨f₀, hf₀_mem⟩, rfl⟩)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    rw [one_div] at hk
    linarith [(hfseq k).le.trans (hf₀_ge k)]
  have hmem : ∀ h : Lp ℝ p μ, h ∈ J ↔ ∀ᵐ x ∂μ, x ∉ supp f₀ → h x = 0 := fun h ↦ by
    constructor
    · intro hh
      let u : Lp ℝ p μ := f₀ + |h|
      have hu_mem : u ∈ J := J.add_mem hf₀_mem (hJ_ideal.abs_mem hh)
      have hμ_sub : μ ((supp f₀ ∪ supp h) \ supp u) = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [Lp.coeFn_add f₀ |h|, Lp.coeFn_abs h,
          (Lp.coeFn_nonneg f₀).mpr hf₀_nonneg, hsupp_ae f₀, hsupp_ae h, hsupp_ae u]
          with x hadd habs hf0_0 hsf0 hsh hsu hx
        rw [Pi.zero_apply] at hf0_0
        have hu_eq : u x = f₀ x + |h x| := by rw [hadd, Pi.add_apply, habs]
        have hpos : 0 < u x := by
          rcases hx.1 with h1 | h2
          · have hf0_pos : 0 < f₀ x := lt_of_le_of_ne hf0_0 (Ne.symm (hsf0.mp h1))
            rw [hu_eq]; linarith [abs_nonneg (h x)]
          · rw [hu_eq]; linarith [abs_pos.mpr (hsh.mp h2)]
        exact hx.2 (hsu.mpr hpos.ne')
      have hν_sub : (supp f₀ ∪ supp h) ≤ᵐ[ν] supp u := ae_subset.mpr
        ((hν_null (((hsupp_meas f₀).union (hsupp_meas h)).diff (hsupp_meas u))).mpr hμ_sub)
      have hle_α : ν.real (supp f₀ ∪ supp h) ≤ α :=
        (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hν_sub)).trans
          (le_csSup hvals_bdd ⟨⟨u, hu_mem⟩, rfl⟩)
      have hadd_real :
          ν.real (supp f₀ ∪ supp h) = ν.real (supp f₀) + ν.real (supp h \ supp f₀) := by
        rw [← Set.union_sdiff_self, measureReal_union disjoint_sdiff_self_right
          ((hsupp_meas h).diff (hsupp_meas f₀))]
      have hdiff_real : ν.real (supp h \ supp f₀) = 0 := by
        have h0 : 0 ≤ ν.real (supp h \ supp f₀) := ENNReal.toReal_nonneg
        linarith [hf₀_val, hle_α, hadd_real]
      have hdiff_μ : μ (supp h \ supp f₀) = 0 :=
        (hν_null ((hsupp_meas h).diff (hsupp_meas f₀))).mp
          ((ENNReal.toReal_eq_zero_iff _).mp hdiff_real |>.resolve_right (measure_ne_top ν _))
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hdiff_μ, hsupp_ae h]
        with x hx hsh hnotA
      by_contra hhx
      exact hx ⟨hsh.mpr hhx, hnotA⟩
    · intro hsupp_h
      have hpos_supp : ∀ᵐ x ∂μ, f₀ x = 0 → (h⁺ : Lp ℝ p μ) x = 0 := by
        rw [posPart_def]
        filter_upwards [hsupp_h, hsupp_ae f₀, Lp.coeFn_sup h 0, Lp.coeFn_zero ℝ p μ]
          with x hx hsf0 hsup h0 hf0x
        have hhx : h x = 0 := hx fun hmem ↦ hsf0.mp hmem hf0x
        rw [hsup, Pi.sup_apply, h0, Pi.zero_apply, hhx, sup_idem]
      have hneg_supp : ∀ᵐ x ∂μ, f₀ x = 0 → (h⁻ : Lp ℝ p μ) x = 0 := by
        rw [negPart_def]
        filter_upwards [hsupp_h, hsupp_ae f₀, Lp.coeFn_sup (-h) 0, Lp.coeFn_neg h,
          Lp.coeFn_zero ℝ p μ] with x hx hsf0 hsup hneg h0 hf0x
        have hhx : h x = 0 := hx fun hmem ↦ hsf0.mp hmem hf0x
        rw [hsup, Pi.sup_apply, hneg, Pi.neg_apply, h0, Pi.zero_apply, hhx, neg_zero, sup_idem]
      rw [← posPart_sub_negPart h]
      exact J.sub_mem
        (mem_of_nonneg_of_ae_zero_imp hJ_closed hJ_ideal hp hf₀_mem
          (_root_.posPart_nonneg h) hpos_supp)
        (mem_of_nonneg_of_ae_zero_imp hJ_closed hJ_ideal hp hf₀_mem
          (_root_.negPart_nonneg h) hneg_supp)
  refine ⟨supp f₀, hsupp_meas f₀, ?_, ?_⟩
  · ext h; rw [hmem h, mem_range_mulOp_linftyIndicator_iff (hsupp_meas f₀) h]
  · ext h; exact hmem h

/-- A submodule `J : Submodule ℝ (Lp ℝ p μ)` (`1 ≤ p < ∞`, `μ` sigma-finite) is a closed lattice
ideal if and only if it is the range of `Lp.mulOp (TauCeti.linftyIndicator μ A hA)` for some
measurable set `A`. -/
theorem isClosed_and_isLatticeIdeal_iff_exists_measurableSet [SigmaFinite μ] (hp : p ≠ ∞)
    (J : Submodule ℝ (Lp ℝ p μ)) :
    IsClosed (J : Set (Lp ℝ p μ)) ∧ IsLatticeIdeal J ↔
      ∃ (A : Set Ω) (hA : MeasurableSet A),
        J = LinearMap.range
          (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap := by
  constructor
  · rintro ⟨hclosed, hideal⟩
    obtain ⟨A, hA, hJ, _⟩ :=
      exists_measurableSet_eq_range_mulOp_of_isClosed_isLatticeIdeal hp hclosed hideal
    exact ⟨A, hA, hJ⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨isClosed_range_mulOp_linftyIndicator hA, isLatticeIdeal_range_mulOp_linftyIndicator hA⟩

end ClosedLatticeIdeals

/-! ### Part 2: Ideal-irreducible positive operators and dimension equivalences -/

section IdealIrreducible

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A continuous linear operator `T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` is *ideal-irreducible* if `T` is
positive and has no nontrivial closed lattice ideal invariant under `T`: every closed lattice ideal
`J : Submodule ℝ (Lp ℝ p μ)` with `MapsTo T J J` equals `⊥` or `⊤`. -/
def IsIdealIrreducible (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) : Prop :=
  IsPositiveLinearMap T ∧
    ∀ J : Submodule ℝ (Lp ℝ p μ), IsClosed (J : Set (Lp ℝ p μ)) → IsLatticeIdeal J →
      Set.MapsTo T J J → J = ⊥ ∨ J = ⊤

/-- Definitional unfolding of `MeasureTheory.Lp.IsIdealIrreducible`. -/
theorem isIdealIrreducible_def (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    IsIdealIrreducible T =
      (IsPositiveLinearMap T ∧
        ∀ J : Submodule ℝ (Lp ℝ p μ), IsClosed (J : Set (Lp ℝ p μ)) → IsLatticeIdeal J →
          Set.MapsTo T J J → J = ⊥ ∨ J = ⊤) :=
  rfl

/-- Characterization of `MeasureTheory.Lp.IsIdealIrreducible`. -/
theorem isIdealIrreducible_iff (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    IsIdealIrreducible T ↔
      IsPositiveLinearMap T ∧
        ∀ J : Submodule ℝ (Lp ℝ p μ), IsClosed (J : Set (Lp ℝ p μ)) → IsLatticeIdeal J →
          Set.MapsTo T J J → J = ⊥ ∨ J = ⊤ :=
  Iff.rfl

theorem IsIdealIrreducible.isPositiveLinearMap {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsIdealIrreducible T) : IsPositiveLinearMap T :=
  hT.1

theorem IsIdealIrreducible.monotone {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsIdealIrreducible T) : Monotone T :=
  hT.1.monotone

theorem IsIdealIrreducible.eq_bot_or_eq_top {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsIdealIrreducible T) {J : Submodule ℝ (Lp ℝ p μ)}
    (hJ_closed : IsClosed (J : Set (Lp ℝ p μ))) (hJ_ideal : IsLatticeIdeal J)
    (hJ_inv : Set.MapsTo T J J) : J = ⊥ ∨ J = ⊤ :=
  hT.2 J hJ_closed hJ_ideal hJ_inv

/-- Invariance of the indicator ideal `range (mulOp 1_A)` under `T` is equivalent to the vanishing
of the off-diagonal compression `mulOp 1_{Aᶜ} ∘L T ∘L mulOp 1_A`. -/
theorem mapsTo_range_mulOp_linftyIndicator_iff (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    {A : Set Ω} (hA : MeasurableSet A) :
    Set.MapsTo T
        (LinearMap.range
          (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap :
          Set (Lp ℝ p μ))
        (LinearMap.range
          (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap :
          Set (Lp ℝ p μ)) ↔
      Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ Aᶜ hA.compl) ∘L T ∘L
        Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA) = 0 := by
  constructor
  · intro hmaps
    refine ContinuousLinearMap.ext fun f ↦ ?_
    exact (mem_range_mulOp_linftyIndicator_iff_mulOp_compl_eq_zero hA _).mp (hmaps ⟨f, rfl⟩)
  · intro hcomp
    rintro _ ⟨f, rfl⟩
    change T (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA) f) ∈
      LinearMap.range (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA)).toLinearMap
    rw [mem_range_mulOp_linftyIndicator_iff_mulOp_compl_eq_zero hA]
    exact DFunLike.congr_fun hcomp f

/-- **Indicator-operator characterization of ideal-irreducibility**: on a sigma-finite measure space
with `1 ≤ p < ∞`, an operator `T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` is ideal-irreducible if and only if
`T` is positive and `Lp.mulOp (1_{Aᶜ}) ∘L T ∘L Lp.mulOp (1_A) ≠ 0` for every measurable set `A`
with `0 < μ A` and `0 < μ Aᶜ`. -/
theorem isIdealIrreducible_iff_forall_indicator [SigmaFinite μ] (hp : p ≠ ∞)
    (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    IsIdealIrreducible T ↔
      IsPositiveLinearMap T ∧
        ∀ (A : Set Ω) (hA : MeasurableSet A), 0 < μ A → 0 < μ Aᶜ →
          Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ Aᶜ hA.compl) ∘L T ∘L
            Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A hA) ≠ 0 := by
  refine ⟨fun hT ↦ ⟨hT.1, fun A hA hμA hμAc hcomp ↦ ?_⟩,
    fun ⟨hpos, hind⟩ ↦ ⟨hpos, fun J hJc hJi hJinv ↦ ?_⟩⟩
  · have hmaps := (mapsTo_range_mulOp_linftyIndicator_iff T hA).mpr hcomp
    rcases hT.2 _ (isClosed_range_mulOp_linftyIndicator hA)
        (isLatticeIdeal_range_mulOp_linftyIndicator hA) hmaps with hbot | htop
    · exact hμA.ne' ((range_mulOp_linftyIndicator_eq_bot_iff hA).mp hbot)
    · exact hμAc.ne' ((range_mulOp_linftyIndicator_eq_top_iff hA).mp htop)
  · obtain ⟨A, hA, rfl, _⟩ :=
      exists_measurableSet_eq_range_mulOp_of_isClosed_isLatticeIdeal hp hJc hJi
    by_contra hne
    push Not at hne
    have hμA : 0 < μ A :=
      pos_iff_ne_zero.mpr (mt (range_mulOp_linftyIndicator_eq_bot_iff hA).mpr hne.1)
    have hμAc : 0 < μ Aᶜ :=
      pos_iff_ne_zero.mpr (mt (range_mulOp_linftyIndicator_eq_top_iff hA).mpr hne.2)
    exact hind A hA hμA hμAc ((mapsTo_range_mulOp_linftyIndicator_iff T hA).mp hJinv)

/-- Helper: if every measurable set has either `μ A = 0` or `μ Aᶜ = 0` and `0 < μ Set.univ`, then
every measurable real-valued function is constant `μ`-almost everywhere. -/
private lemma exists_ae_eq_const_of_forall_measure_eq_zero_or_compl
    (hatom : ∀ A : Set Ω, MeasurableSet A → μ A = 0 ∨ μ Aᶜ = 0)
    (hμ : μ Set.univ ≠ 0) {f : Ω → ℝ} (hf : Measurable f) :
    ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c := by
  let S : Set ℝ := {t : ℝ | μ {x | t < f x} = 0}
  have hS_ne : S.Nonempty := by
    by_contra h
    have hle : ∀ n : ℕ, μ {x | f x ≤ (n : ℝ)} = 0 := fun n ↦ by
      have hm : MeasurableSet {x | (n : ℝ) < f x} := measurableSet_lt measurable_const hf
      have hc : ({x | (n : ℝ) < f x})ᶜ = {x | f x ≤ (n : ℝ)} := by ext x; simp
      exact hc ▸ (hatom _ hm).resolve_left fun h0 ↦ h ⟨(n : ℝ), h0⟩
    have huniv : (Set.univ : Set Ω) = ⋃ n : ℕ, {x | f x ≤ (n : ℝ)} := by
      ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact exists_nat_ge (f x)
    exact hμ (huniv ▸ measure_iUnion_null hle)
  have hS_bdd : BddBelow S := by
    by_contra h
    have hall : ∀ n : ℕ, ∃ t ∈ S, t < -(n : ℝ) := fun n ↦ by
      by_contra hno; push Not at hno; exact h ⟨-(n : ℝ), hno⟩
    have hge : ∀ n : ℕ, μ {x | -(n : ℝ) ≤ f x} = 0 := fun n ↦ by
      obtain ⟨t, htS, htn⟩ := hall n
      exact measure_mono_null (fun x hx ↦ htn.trans_le hx) htS
    have huniv : (Set.univ : Set Ω) = ⋃ n : ℕ, {x | -(n : ℝ) ≤ f x} := by
      ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge (-f x)
      exact ⟨n, by linarith⟩
    exact hμ (huniv ▸ measure_iUnion_null hge)
  let c : ℝ := sInf S
  refine ⟨c, ?_⟩
  have hgt_zero : ∀ k : ℕ, μ {x | c + ((k : ℝ) + 1)⁻¹ < f x} = 0 := fun k ↦ by
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨t, htS, htc⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right c hpos)
    exact measure_mono_null (fun x hx ↦ htc.trans hx) htS
  have hlt_zero : ∀ k : ℕ, μ {x | f x ≤ c - ((k : ℝ) + 1)⁻¹} = 0 := fun k ↦ by
    have hnot : c - ((k : ℝ) + 1)⁻¹ ∉ S := fun hmem ↦ by
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith [csInf_le hS_bdd hmem]
    have hm : MeasurableSet {x | c - ((k : ℝ) + 1)⁻¹ < f x} :=
      measurableSet_lt measurable_const hf
    have hc : ({x | c - ((k : ℝ) + 1)⁻¹ < f x})ᶜ = {x | f x ≤ c - ((k : ℝ) + 1)⁻¹} := by
      ext x; simp
    exact hc ▸ (hatom _ hm).resolve_left hnot
  have h1 : ∀ᵐ x ∂μ, ∀ k : ℕ, f x ≤ c + ((k : ℝ) + 1)⁻¹ :=
    ae_all_iff.mpr fun k ↦ (measure_eq_zero_iff_ae_notMem.mp (hgt_zero k)).mono
      fun _ hx ↦ not_lt.mp hx
  have h2 : ∀ᵐ x ∂μ, ∀ k : ℕ, c - ((k : ℝ) + 1)⁻¹ < f x :=
    ae_all_iff.mpr fun k ↦ (measure_eq_zero_iff_ae_notMem.mp (hlt_zero k)).mono
      fun _ hx ↦ not_le.mp hx
  filter_upwards [h1, h2] with x hx1 hx2
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; rw [one_div] at hk; linarith [hx1 k]
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; rw [one_div] at hk; linarith [hx2 k]

/-- On a sigma-finite measure space with `1 ≤ p ≤ ∞`, existence of a measurable split
`0 < μ A₀`, `0 < μ A₀ᶜ` is equivalent to `2 ≤ Module.rank ℝ (Lp ℝ p μ)`. -/
theorem exists_measurableSet_split_iff_two_le_rank [SigmaFinite μ] :
    (∃ A₀ : Set Ω, MeasurableSet A₀ ∧ 0 < μ A₀ ∧ 0 < μ A₀ᶜ) ↔
      2 ≤ Module.rank ℝ (Lp ℝ p μ) := by
  constructor
  · rintro ⟨A₀, hA₀, hμA₀, hμA₀c⟩
    obtain ⟨B₁, hB₁, hB₁A, hμB₁_pos, hμB₁_top⟩ := Measure.exists_subset_measure_lt_top hA₀ hμA₀
    obtain ⟨B₂, hB₂, hB₂Ac, hμB₂_pos, hμB₂_top⟩ :=
      Measure.exists_subset_measure_lt_top hA₀.compl hμA₀c
    let e₁ : Lp ℝ p μ := indicatorConstLp p hB₁ hμB₁_top.ne (1 : ℝ)
    let e₂ : Lp ℝ p μ := indicatorConstLp p hB₂ hμB₂_top.ne (1 : ℝ)
    have hli : LinearIndependent ℝ ![e₁, e₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h_ae : (fun x ↦ g 0 * e₁ x + g 1 * e₂ x) =ᵐ[μ] 0 := by
        filter_upwards [Lp.coeFn_add (g 0 • e₁) (g 1 • e₂), Lp.coeFn_smul (g 0) e₁,
          Lp.coeFn_smul (g 1) e₂, Lp.coeFn_zero ℝ p μ] with x hadd hs1 hs2 h0
        have hsum : (g 0 • e₁ + g 1 • e₂ : Lp ℝ p μ) = 0 := by
          simpa [Fin.sum_univ_two] using hg
        have hx0 := congrFun (congrArg (fun f : Lp ℝ p μ ↦ (f : Ω → ℝ)) hsum) x
        rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, h0, Pi.zero_apply] at hx0
        exact hx0
      fin_cases i
      · by_contra hg0
        refine indicatorConstLp_one_ne_zero (p := p) hB₁ hμB₁_pos hμB₁_top (Lp.ext ?_)
        filter_upwards [h_ae,
          indicatorConstLp_coeFn (p := p) (hs := hB₁) (hμs := hμB₁_top.ne) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := p) (hs := hB₂) (hμs := hμB₂_top.ne) (c := (1 : ℝ)),
          Lp.coeFn_zero ℝ p μ] with x hx h1 h2 h0
        rw [h0, Pi.zero_apply]
        by_cases hxB₁ : x ∈ B₁
        · have hxB₂ : x ∉ B₂ := fun hmem ↦ hB₂Ac hmem (hB₁A hxB₁)
          rw [Pi.zero_apply] at hx
          rw [h2, Set.indicator_of_notMem hxB₂, mul_zero, add_zero] at hx
          exact (mul_eq_zero.mp hx).resolve_left hg0
        · rw [h1, Set.indicator_of_notMem hxB₁]
      · by_contra hg1
        refine indicatorConstLp_one_ne_zero (p := p) hB₂ hμB₂_pos hμB₂_top (Lp.ext ?_)
        filter_upwards [h_ae,
          indicatorConstLp_coeFn (p := p) (hs := hB₁) (hμs := hμB₁_top.ne) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := p) (hs := hB₂) (hμs := hμB₂_top.ne) (c := (1 : ℝ)),
          Lp.coeFn_zero ℝ p μ] with x hx h1 h2 h0
        rw [h0, Pi.zero_apply]
        by_cases hxB₂ : x ∈ B₂
        · have hxB₁ : x ∉ B₁ := fun hmem ↦ hB₂Ac hxB₂ (hB₁A hmem)
          rw [Pi.zero_apply] at hx
          rw [h1, Set.indicator_of_notMem hxB₁, mul_zero, zero_add] at hx
          exact (mul_eq_zero.mp hx).resolve_left hg1
        · rw [h2, Set.indicator_of_notMem hxB₂]
    simpa using hli.cardinal_lift_le_rank
  · intro hrank
    by_contra hno
    push Not at hno
    have hatom : ∀ A : Set Ω, MeasurableSet A → μ A = 0 ∨ μ Aᶜ = 0 := fun A hA ↦ by
      by_cases hμA : μ A = 0
      · exact Or.inl hμA
      · exact Or.inr (le_antisymm (hno A hA (pos_iff_ne_zero.mpr hμA)) bot_le)
    by_cases hμ0 : μ Set.univ = 0
    · have : Subsingleton (Lp ℝ p μ) := ⟨fun f g ↦ Lp.ext <| by
        rw [Filter.EventuallyEq, ae_iff]
        exact measure_mono_null (Set.subset_univ _) hμ0⟩
      rw [rank_subsingleton'] at hrank
      norm_num at hrank
    · have hμ_top : μ Set.univ ≠ ∞ := by
        have hex : ∃ n : ℕ, μ (spanningSets μ n) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hμ0 (by rw [← iUnion_spanningSets μ]; exact measure_iUnion_null hall)
        obtain ⟨n, hn⟩ := hex
        have hcompl : μ (spanningSets μ n)ᶜ = 0 :=
          (hatom _ (measurableSet_spanningSets μ n)).resolve_left hn
        have heq : μ Set.univ = μ (spanningSets μ n) := by
          conv_lhs => rw [← Set.union_compl_self (spanningSets μ n)]
          rw [measure_union disjoint_compl_right (measurableSet_spanningSets μ n).compl,
            hcompl, add_zero]
        rw [heq]
        exact (measure_spanningSets_lt_top μ n).ne
      let e : Lp ℝ p μ := indicatorConstLp p MeasurableSet.univ hμ_top (1 : ℝ)
      have hspan : Submodule.span ℝ ({e} : Set (Lp ℝ p μ)) = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro f
        obtain ⟨c, hc⟩ := exists_ae_eq_const_of_forall_measure_eq_zero_or_compl hatom hμ0
          (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
        have hfe : f = c • e := by
          refine Lp.ext ?_
          filter_upwards [(Lp.aestronglyMeasurable f).ae_eq_mk, hc, Lp.coeFn_smul c e,
            indicatorConstLp_coeFn (p := p) (hs := MeasurableSet.univ) (hμs := hμ_top)
              (c := (1 : ℝ))] with x hmk hcx hsmul he
          rw [hmk, hcx, hsmul, Pi.smul_apply, smul_eq_mul, he, Set.indicator_univ, mul_one]
        rw [hfe]
        exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      have hle1 : Module.rank ℝ (Lp ℝ p μ) ≤ 1 := by
        rw [← rank_top (R := ℝ) (M := Lp ℝ p μ), ← hspan]
        exact (rank_span_le ({e} : Set (Lp ℝ p μ))).trans (by simp)
      have h2le1 : (2 : Cardinal) ≤ 1 := hrank.trans hle1
      norm_num at h2le1

/-- Equivalence between a measurable split `0 < μ A₀`, `0 < μ A₀ᶜ` and the non-degeneracy condition
`¬ Subsingleton (Lp ℝ p μ) ∧ Module.finrank ℝ (Lp ℝ p μ) ≠ 1` (valid for both finite-dimensional
and infinite-dimensional `Lp ℝ p μ`). -/
theorem exists_measurableSet_split_iff_finrank_ne_one [SigmaFinite μ] :
    (∃ A₀ : Set Ω, MeasurableSet A₀ ∧ 0 < μ A₀ ∧ 0 < μ A₀ᶜ) ↔
      ¬ Subsingleton (Lp ℝ p μ) ∧ Module.finrank ℝ (Lp ℝ p μ) ≠ 1 := by
  rw [exists_measurableSet_split_iff_two_le_rank (p := p)]
  constructor
  · intro hrank
    refine ⟨fun hsub ↦ ?_, fun h1 ↦ ?_⟩
    · rw [rank_subsingleton'] at hrank; norm_num at hrank
    · rw [Cardinal.toNat_eq_one.mp h1] at hrank; norm_num at hrank
  · rintro ⟨hnsub, hne1⟩
    have : Nontrivial (Lp ℝ p μ) := not_subsingleton_iff_nontrivial.mp hnsub
    have hpos : 0 < Module.rank ℝ (Lp ℝ p μ) := rank_pos
    have hne1' : Module.rank ℝ (Lp ℝ p μ) ≠ 1 := fun h1 ↦ hne1 (by simp [Module.finrank, h1])
    by_contra hlt
    push Not at hlt
    have hlt2 : Module.rank ℝ (Lp ℝ p μ) < (2 : ℕ) := by simpa using hlt
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (hlt2.trans (Cardinal.natCast_lt_aleph0 (n := 2)))
    rw [hn] at hpos hne1' hlt2
    have hn_pos : 0 < n := by exact_mod_cast hpos
    have hn_ne1 : n ≠ 1 := fun h ↦ hne1' (by simp [h])
    have hn_lt2 : n < 2 := by exact_mod_cast hlt2
    omega

/-- Every ideal-irreducible operator on `Lp ℝ p μ` (`μ` sigma-finite) with a measurable split
`0 < μ A₀`, `0 < μ A₀ᶜ` is nonzero. -/
theorem IsIdealIrreducible.ne_zero [SigmaFinite μ] {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsIdealIrreducible T)
    (hA₀ : ∃ A₀ : Set Ω, MeasurableSet A₀ ∧ 0 < μ A₀ ∧ 0 < μ A₀ᶜ) :
    T ≠ 0 := by
  rintro rfl
  obtain ⟨A₀, hA₀, hμA₀, hμA₀c⟩ := hA₀
  have hmaps : Set.MapsTo (0 : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
      (LinearMap.range
        (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A₀ hA₀)).toLinearMap :
        Set (Lp ℝ p μ))
      (LinearMap.range
        (Lp.mulOp (E := ℝ) (p := p) (TauCeti.linftyIndicator μ A₀ hA₀)).toLinearMap :
        Set (Lp ℝ p μ)) := fun _ _ ↦ Submodule.zero_mem _
  rcases hT.eq_bot_or_eq_top (isClosed_range_mulOp_linftyIndicator hA₀)
      (isLatticeIdeal_range_mulOp_linftyIndicator hA₀) hmaps with hbot | htop
  · exact hμA₀.ne' ((range_mulOp_linftyIndicator_eq_bot_iff hA₀).mp hbot)
  · exact hμA₀c.ne' ((range_mulOp_linftyIndicator_eq_top_iff hA₀).mp htop)

/-- Every ideal-irreducible operator on a sigma-finite space `Lp ℝ p μ` that is neither trivial nor
one-dimensional is nonzero. -/
theorem IsIdealIrreducible.ne_zero_of_finrank_ne_one [SigmaFinite μ] {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsIdealIrreducible T)
    (hnsub : ¬ Subsingleton (Lp ℝ p μ)) (hne1 : Module.finrank ℝ (Lp ℝ p μ) ≠ 1) :
    T ≠ 0 :=
  hT.ne_zero <| (exists_measurableSet_split_iff_finrank_ne_one (μ := μ) (p := p)).mpr ⟨hnsub, hne1⟩

end IdealIrreducible

/-! ### Part 3: de Pagter's theorem via Lomonosov's Lemma -/

section DePagterHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

/-- Pointwise modulus `|f|` of `f : Lp ℂ p μ` as a nonnegative element of `Lp ℝ p μ`. -/
private def absLp (f : Lp ℂ p μ) : Lp ℝ p μ :=
  (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)

private lemma coeFn_absLp (f : Lp ℂ p μ) : (absLp f : Ω → ℝ) =ᵐ[μ] fun x ↦ ‖f x‖ :=
  (Lp.memLp f).norm.coeFn_toLp

private lemma absLp_nonneg (f : Lp ℂ p μ) : 0 ≤ absLp f := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_absLp f] with x hx
  rw [hx]; exact norm_nonneg _

private lemma norm_absLp (f : Lp ℂ p μ) : ‖absLp f‖ = ‖f‖ := by
  have h : ∀ᵐ x ∂μ, ‖(absLp f : Ω → ℝ) x‖ = ‖f x‖ := by
    filter_upwards [coeFn_absLp f] with x hx
    rw [hx, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx ↦ hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx ↦ hx.ge))

private lemma absLp_add_le (f g : Lp ℂ p μ) : absLp (f + g) ≤ absLp f + absLp g := by
  rw [← Lp.coeFn_le]
  filter_upwards [coeFn_absLp (f + g), coeFn_absLp f, coeFn_absLp g,
    Lp.coeFn_add (absLp f) (absLp g), Lp.coeFn_add f g] with x hfg hf hg hadd1 hadd2
  rw [hfg, hadd1, Pi.add_apply, hf, hg, hadd2, Pi.add_apply]
  exact norm_add_le (f x) (g x)

private lemma absLp_smul (c : ℂ) (f : Lp ℂ p μ) : absLp (c • f) = ‖c‖ • absLp f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_absLp (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_smul ‖c‖ (absLp f), coeFn_absLp f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, norm_smul, h3, Pi.smul_apply, smul_eq_mul, h4]

end DePagterHelpers

section DePagter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def ofRealLp : Lp ℝ p μ →L[ℝ] Lp ℂ p μ := Complex.ofRealCLM.compLpL p μ

private def reLp : Lp ℂ p μ →L[ℝ] Lp ℝ p μ := Complex.reCLM.compLpL p μ

private def imLp : Lp ℂ p μ →L[ℝ] Lp ℝ p μ := Complex.imCLM.compLpL p μ

private lemma coeFn_ofRealLp (u : Lp ℝ p μ) : (ofRealLp u : Ω → ℂ) =ᵐ[μ] fun x ↦ (u x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL (p := p) (μ := μ) u

private lemma coeFn_reLp (f : Lp ℂ p μ) : (reLp f : Ω → ℝ) =ᵐ[μ] fun x ↦ (f x).re :=
  Complex.reCLM.coeFn_compLpL (p := p) (μ := μ) f

private lemma coeFn_imLp (f : Lp ℂ p μ) : (imLp f : Ω → ℝ) =ᵐ[μ] fun x ↦ (f x).im :=
  Complex.imCLM.coeFn_compLpL (p := p) (μ := μ) f

private lemma eq_ofRealLp_re_add_I_smul_im (f : Lp ℂ p μ) :
    f = ofRealLp (reLp f) + Complex.I • ofRealLp (imLp f) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (ofRealLp (reLp f)) (Complex.I • ofRealLp (imLp f)),
    Lp.coeFn_smul Complex.I (ofRealLp (imLp f)), coeFn_ofRealLp (reLp f),
    coeFn_ofRealLp (imLp f), coeFn_reLp f, coeFn_imLp f] with x hadd hsmul hofre hofim hre him
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hofre, hofim, hre, him,
    mul_comm Complex.I]
  exact (Complex.re_add_im (f x)).symm

private lemma reLp_ofRealLp (u : Lp ℝ p μ) : reLp (ofRealLp u) = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reLp (ofRealLp u), coeFn_ofRealLp u] with x hre hof
  rw [hre, hof, Complex.ofReal_re]

private lemma imLp_ofRealLp (u : Lp ℝ p μ) : imLp (ofRealLp u) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_imLp (ofRealLp u), coeFn_ofRealLp u, Lp.coeFn_zero ℝ p μ] with x him hof h0
  rw [him, hof, h0, Pi.zero_apply, Complex.ofReal_im]

/-- Complex-linear extension `T_ℂ : Lp ℂ p μ →L[ℂ] Lp ℂ p μ` of a bounded real operator
`T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ`. -/
private def complexExt (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofRealLp (T (reLp f)) + Complex.I • ofRealLp (T (imLp f))
      map_add' := fun f g ↦ by simp only [map_add, smul_add]; abel
      map_smul' := fun c f ↦ by
        have hre : reLp (c • f) = c.re • reLp f - c.im • imLp f := by
          refine Lp.ext ?_
          filter_upwards [coeFn_reLp (c • f), Lp.coeFn_smul c f,
            Lp.coeFn_sub (c.re • reLp f) (c.im • imLp f), Lp.coeFn_smul c.re (reLp f),
            Lp.coeFn_smul c.im (imLp f), coeFn_reLp f, coeFn_imLp f] with x h1 h2 h3 h4 h5 h6 h7
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, Pi.smul_apply,
            Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6, h7, Complex.mul_re]
        have him : imLp (c • f) = c.re • imLp f + c.im • reLp f := by
          refine Lp.ext ?_
          filter_upwards [coeFn_imLp (c • f), Lp.coeFn_smul c f,
            Lp.coeFn_add (c.re • imLp f) (c.im • reLp f), Lp.coeFn_smul c.re (imLp f),
            Lp.coeFn_smul c.im (reLp f), coeFn_reLp f, coeFn_imLp f] with x h1 h2 h3 h4 h5 h6 h7
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.add_apply, h4, h5, Pi.smul_apply,
            Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6, h7, Complex.mul_im]
        dsimp only [RingHom.id_apply]
        rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
          map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub (c.re • ofRealLp (T (reLp f))) (c.im • ofRealLp (T (imLp f))),
          Lp.coeFn_add (c.re • ofRealLp (T (reLp f)) - c.im • ofRealLp (T (imLp f)))
            (Complex.I • (c.re • ofRealLp (T (imLp f)) + c.im • ofRealLp (T (reLp f)))),
          Lp.coeFn_smul Complex.I (c.re • ofRealLp (T (imLp f)) + c.im • ofRealLp (T (reLp f))),
          Lp.coeFn_add (c.re • ofRealLp (T (imLp f))) (c.im • ofRealLp (T (reLp f))),
          Lp.coeFn_smul c.re (ofRealLp (T (reLp f))), Lp.coeFn_smul c.im (ofRealLp (T (imLp f))),
          Lp.coeFn_smul c.re (ofRealLp (T (imLp f))), Lp.coeFn_smul c.im (ofRealLp (T (reLp f))),
          Lp.coeFn_smul c (ofRealLp (T (reLp f)) + Complex.I • ofRealLp (T (imLp f))),
          Lp.coeFn_add (ofRealLp (T (reLp f))) (Complex.I • ofRealLp (T (imLp f))),
          Lp.coeFn_smul Complex.I (ofRealLp (T (imLp f)))]
          with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        conv_rhs => rw [← Complex.re_add_im c]
        ring_nf; simp [Complex.I_sq]; ring }
    (‖ofRealLp (p := p) (μ := μ)‖ * ‖T‖ * (‖reLp (p := p) (μ := μ)‖ + ‖imLp (p := p) (μ := μ)‖))
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hbd : ∀ L : Lp ℂ p μ →L[ℝ] Lp ℝ p μ,
          ‖ofRealLp (T (L f))‖ ≤ ‖ofRealLp (p := p) (μ := μ)‖ * ‖T‖ * ‖L‖ * ‖f‖ := fun L ↦ by
        calc ‖ofRealLp (T (L f))‖
            ≤ ‖ofRealLp (p := p) (μ := μ)‖ * ‖T (L f)‖ := ofRealLp.le_opNorm _
          _ ≤ ‖ofRealLp (p := p) (μ := μ)‖ * (‖T‖ * (‖L‖ * ‖f‖)) := by
              gcongr; exact (T.le_opNorm _).trans (by gcongr; exact L.le_opNorm f)
          _ = ‖ofRealLp (p := p) (μ := μ)‖ * ‖T‖ * ‖L‖ * ‖f‖ := by ring
      calc ‖ofRealLp (T (reLp f)) + Complex.I • ofRealLp (T (imLp f))‖
          ≤ ‖ofRealLp (T (reLp f))‖ + ‖Complex.I • ofRealLp (T (imLp f))‖ := norm_add_le _ _
        _ = ‖ofRealLp (T (reLp f))‖ + ‖ofRealLp (T (imLp f))‖ := by
            rw [norm_smul, Complex.norm_I, one_mul]
        _ ≤ ‖ofRealLp (p := p) (μ := μ)‖ * ‖T‖ * ‖reLp (p := p) (μ := μ)‖ * ‖f‖ +
            ‖ofRealLp (p := p) (μ := μ)‖ * ‖T‖ * ‖imLp (p := p) (μ := μ)‖ * ‖f‖ :=
            add_le_add (hbd reLp) (hbd imLp)
        _ = _ := by ring)

private lemma complexExt_ofRealLp (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (u : Lp ℝ p μ) :
    complexExt T (ofRealLp u) = ofRealLp (T u) := by
  change ofRealLp (T (reLp (ofRealLp u))) + Complex.I • ofRealLp (T (imLp (ofRealLp u))) = _
  rw [reLp_ofRealLp, imLp_ofRealLp, map_zero, map_zero, smul_zero, add_zero]

private lemma complexExt_isCompactOperator {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsCompactOperator T) : IsCompactOperator (complexExt T) := by
  let smulI : Lp ℂ p μ →L[ℝ] Lp ℂ p μ :=
    (Complex.I • ContinuousLinearMap.id ℂ (Lp ℂ p μ)).restrictScalars ℝ
  exact ((hT.comp_clm reLp).clm_comp ofRealLp).add
    (((hT.comp_clm imLp).clm_comp ofRealLp).clm_comp smulI)

private lemma complexExt_ne_zero {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT0 : T ≠ 0) :
    complexExt T ≠ 0 := fun h0 ↦ hT0 <| ContinuousLinearMap.ext fun u ↦ by
  have hu : ofRealLp (T u) = 0 := by rw [← complexExt_ofRealLp T u, h0]; rfl
  have hru := congrArg reLp hu
  rwa [reLp_ofRealLp, map_zero] at hru

/-- Modulus domination for the complex extension of a positive operator:
`|T_ℂ f| ≤ T |f|` in `Lp ℝ p μ`. -/
private lemma absLp_complexExt_le {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsPositiveLinearMap T) (f : Lp ℂ p μ) :
    absLp (complexExt T f) ≤ T (absLp f) := by
  have hrot : ∀ θ : ℝ, Real.cos θ • T (reLp f) + Real.sin θ • T (imLp f) ≤ T (absLp f) := fun θ ↦ by
    have hle : Real.cos θ • reLp f + Real.sin θ • imLp f ≤ absLp f := by
      rw [← Lp.coeFn_le]
      filter_upwards [Lp.coeFn_add (Real.cos θ • reLp f) (Real.sin θ • imLp f),
        Lp.coeFn_smul (Real.cos θ) (reLp f), Lp.coeFn_smul (Real.sin θ) (imLp f),
        coeFn_reLp f, coeFn_imLp f, coeFn_absLp f] with x hadd hs1 hs2 hre him habs
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hre, him, habs]
      have hre_eq : Real.cos θ * (f x).re + Real.sin θ * (f x).im =
          (Complex.exp (-(θ : ℂ) * Complex.I) * f x).re := by
        rw [Complex.mul_re, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
        ring
      rw [hre_eq]
      calc (Complex.exp (-(θ : ℂ) * Complex.I) * f x).re
          ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * f x‖ := Complex.re_le_norm _
        _ = ‖f x‖ := by
            rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    simpa [map_add, map_smul] using hT.monotone hle
  have hq_ae : ∀ᵐ x ∂μ, ∀ q : ℚ,
      Real.cos (q : ℝ) * (T (reLp f) x) + Real.sin (q : ℝ) * (T (imLp f) x) ≤ T (absLp f) x := by
    refine ae_all_iff.mpr fun q ↦ ?_
    filter_upwards [(Lp.coeFn_le _ _).mpr (hrot (q : ℝ)),
      Lp.coeFn_add (Real.cos (q : ℝ) • T (reLp f)) (Real.sin (q : ℝ) • T (imLp f)),
      Lp.coeFn_smul (Real.cos (q : ℝ)) (T (reLp f)),
      Lp.coeFn_smul (Real.sin (q : ℝ)) (T (imLp f))] with x hle hadd hs1 hs2
    rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hle
    exact hle
  rw [← Lp.coeFn_le]
  filter_upwards [coeFn_absLp (complexExt T f), hq_ae,
    Lp.coeFn_add (ofRealLp (T (reLp f))) (Complex.I • ofRealLp (T (imLp f))),
    Lp.coeFn_smul Complex.I (ofRealLp (T (imLp f))),
    coeFn_ofRealLp (T (reLp f)), coeFn_ofRealLp (T (imLp f))]
    with x habs hqx hadd hsmul hofre hofim
  rw [habs]
  have hz : complexExt T f x = (T (reLp f) x : ℂ) + Complex.I * (T (imLp f) x : ℂ) := by
    change (ofRealLp (T (reLp f)) + Complex.I • ofRealLp (T (imLp f))) x = _
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hofre, hofim]
  have hall : ∀ θ : ℝ, Real.cos θ * T (reLp f) x + Real.sin θ * T (imLp f) x ≤ T (absLp f) x := by
    intro θ
    have hcont : Continuous (fun t : ℝ ↦ Real.cos t * T (reLp f) x + Real.sin t * T (imLp f) x) :=
      (Real.continuous_cos.mul continuous_const).add (Real.continuous_sin.mul continuous_const)
    have hcl : IsClosed {t : ℝ | Real.cos t * T (reLp f) x + Real.sin t * T (imLp f) x ≤
        T (absLp f) x} := isClosed_Iic.preimage hcont
    have hsub : Set.range ((↑) : ℚ → ℝ) ⊆
        {t : ℝ | Real.cos t * T (reLp f) x + Real.sin t * T (imLp f) x ≤ T (absLp f) x} := by
      rintro _ ⟨q, rfl⟩; exact hqx q
    have huniv := Set.eq_univ_of_subset (closure_minimal hsub hcl) Rat.denseRange_cast.closure_eq
    have hθ : θ ∈ {t : ℝ | Real.cos t * T (reLp f) x + Real.sin t * T (imLp f) x ≤
        T (absLp f) x} := huniv.symm ▸ Set.mem_univ θ
    exact hθ
  let z : ℂ := complexExt T f x
  have hnorm_eq : ‖z‖ = Real.cos (Complex.arg z) * z.re + Real.sin (Complex.arg z) * z.im := by
    by_cases hz0 : z = 0
    · simp [hz0]
    · rw [Complex.cos_arg hz0, Complex.sin_arg]
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hsq : z.re * z.re + z.im * z.im = ‖z‖ * ‖z‖ := by
        rw [Complex.norm_def, Real.mul_self_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]
      field_simp [hpos.ne']
      linarith
  have hz_re : z.re = T (reLp f) x := by simp [z, hz]
  have hz_im : z.im = T (imLp f) x := by simp [z, hz]
  rw [show ‖complexExt T f x‖ = ‖z‖ from rfl, hnorm_eq, hz_re, hz_im]
  exact hall (Complex.arg z)

/-- Helper: if `P : ℝ[X]` has nonnegative coefficients and `T` is positive, then
`Polynomial.aeval T P` is positive. -/
private lemma isPositiveLinearMap_aeval {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsPositiveLinearMap T) {P : ℝ[X]} (hP : ∀ k, 0 ≤ P.coeff k) :
    IsPositiveLinearMap (Polynomial.aeval T P) := by
  have hpow : ∀ k : ℕ, IsPositiveLinearMap (T ^ k) := fun k ↦ by
    induction k with
    | zero => intro f hf; exact hf
    | succ k ih => intro f hf; rw [pow_succ']; exact hT (ih hf)
  intro f hf
  rw [Polynomial.aeval_eq_sum_range]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  exact Finset.sum_nonneg fun k _ ↦ smul_nonneg (hP k) (hpow k hf)

/-- Case 1 of de Pagter's theorem: if the subalgebra generated by `T_ℂ` and `Set.range Lp.mulOp`
is not transitive on `Lp ℂ p μ`, then `T` is not ideal-irreducible. -/
private lemma not_isIdealIrreducible_of_not_isTransitive {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hnot : ¬ (Algebra.adjoin ℂ ({complexExt T} ∪
      Set.range (Lp.mulOp (𝕜 := ℂ) (E := ℂ) (p := p) (μ := μ)))).IsTransitive) :
    ¬ IsIdealIrreducible T := by
  intro hT_irr
  let 𝒜 : Subalgebra ℂ (Lp ℂ p μ →L[ℂ] Lp ℂ p μ) :=
    Algebra.adjoin ℂ ({complexExt T} ∪ Set.range (Lp.mulOp (𝕜 := ℂ) (E := ℂ) (p := p) (μ := μ)))
  rw [Subalgebra.isTransitive_iff_forall_closed_invariant] at hnot
  push Not at hnot
  obtain ⟨V, hV_closed, hV_inv, hV_ne_bot, hV_ne_top⟩ := hnot
  have hT_inv : ∀ f ∈ V, complexExt T f ∈ V := fun f hf ↦
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      (hV_inv ⟨complexExt T, Algebra.subset_adjoin (Or.inl rfl)⟩) f hf
  have hmul_inv : ∀ (a : Lp ℂ ∞ μ) (f : Lp ℂ p μ), f ∈ V → Lp.mulOp a f ∈ V := fun a f hf ↦
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      (hV_inv ⟨Lp.mulOp a, Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)⟩) f hf
  let J : Submodule ℝ (Lp ℝ p μ) := (V.restrictScalars ℝ).comap ofRealLp.toLinearMap
  have hJ_closed : IsClosed (J : Set (Lp ℝ p μ)) := hV_closed.preimage ofRealLp.continuous
  have hJ_maps : Set.MapsTo T J J := fun u hu ↦ by
    change ofRealLp (T u) ∈ V
    rw [← complexExt_ofRealLp T u]
    exact hT_inv (ofRealLp u) hu
  have hJ_ideal : IsLatticeIdeal J := by
    refine (isLatticeIdeal_iff J).mpr fun u v hv huv ↦ ?_
    change ofRealLp u ∈ V
    let a : Ω → ℂ := fun x ↦ ((u x / v x : ℝ) : ℂ)
    have ha_meas : AEStronglyMeasurable a μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable u).aemeasurable.div
          (Lp.aestronglyMeasurable v).aemeasurable).aestronglyMeasurable
    have ha_bound : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1 := by
      rw [← Lp.coeFn_le] at huv
      filter_upwards [huv, Lp.coeFn_abs u, Lp.coeFn_abs v] with x hle hua hva
      rw [hua, hva] at hle
      dsimp only [a]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
      by_cases hvx : v x = 0
      · simp [hvx]
      · exact (div_le_one (abs_pos.mpr hvx)).mpr hle
    have ha_mem : MemLp a ∞ μ := memLp_top_of_bound ha_meas 1 ha_bound
    have hmul_eq : Lp.mulOp (E := ℂ) (p := p) (ha_mem.toLp a) (ofRealLp v) = ofRealLp u := by
      refine Lp.ext ?_
      rw [← Lp.coeFn_le] at huv
      filter_upwards [Lp.coeFn_mulOp (ha_mem.toLp a) (ofRealLp v), ha_mem.coeFn_toLp,
        coeFn_ofRealLp v, coeFn_ofRealLp u, huv, Lp.coeFn_abs u, Lp.coeFn_abs v]
        with x h1 h2 h3 h4 hle hua hva
      rw [h1, h2, h3, h4, smul_eq_mul]
      dsimp only [a]
      rw [hua, hva] at hle
      by_cases hvx : v x = 0
      · rw [hvx, abs_zero] at hle
        simp [hvx, abs_nonpos_iff.mp hle]
      · rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hvx]
    rw [← hmul_eq]
    exact hmul_inv (ha_mem.toLp a) (ofRealLp v) hv
  rcases hT_irr.eq_bot_or_eq_top hJ_closed hJ_ideal hJ_maps with hbot | htop
  · obtain ⟨f, hfV, hf0⟩ := V.ne_bot_iff.mp hV_ne_bot
    let w : Ω → ℂ := fun x ↦ star (f x) / (‖f x‖ : ℂ)
    have hw_meas : AEStronglyMeasurable w μ :=
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable f)).aemeasurable.div
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable f).norm).aemeasurable).aestronglyMeasurable
    have hw_bound : ∀ᵐ x ∂μ, ‖w x‖ ≤ 1 := Eventually.of_forall fun x ↦ by
      dsimp only [w]
      by_cases hfx : f x = 0
      · simp [hfx]
      · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), div_self (norm_pos_iff.mpr hfx).ne']
    have hw_mem : MemLp w ∞ μ := memLp_top_of_bound hw_meas 1 hw_bound
    have hmul_abs : Lp.mulOp (E := ℂ) (p := p) (hw_mem.toLp w) f = ofRealLp (absLp f) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_mulOp (hw_mem.toLp w) f, hw_mem.coeFn_toLp,
        coeFn_ofRealLp (absLp f), coeFn_absLp f] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4, smul_eq_mul]
      dsimp only [w]
      by_cases hfx : f x = 0
      · simp [hfx]
      · have hnorm_ne : (‖f x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hfx).ne'
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ hnorm_ne]
    have habs_mem : absLp f ∈ J := by
      change ofRealLp (absLp f) ∈ V
      rw [← hmul_abs]
      exact hmul_inv (hw_mem.toLp w) f hfV
    rw [hbot, Submodule.mem_bot] at habs_mem
    exact hf0 (norm_eq_zero.mp (by rw [← norm_absLp f, habs_mem, norm_zero]))
  · apply hV_ne_top
    rw [Submodule.eq_top_iff']
    intro f
    rw [eq_ofRealLp_re_add_I_smul_im f]
    exact V.add_mem (by change reLp f ∈ J; simp [htop])
      (V.smul_mem Complex.I (by change imLp f ∈ J; simp [htop]))

/-- Case 2 helper: every operator `S` in the `ℂ`-subalgebra generated by `T_ℂ` and
`Set.range Lp.mulOp` is majorized in modulus by `Polynomial.aeval T P` for some polynomial
`P : ℝ[X]` with nonnegative coefficients. -/
private lemma exists_poly_nonneg_absLp_le_of_mem_adjoin {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsPositiveLinearMap T) {S : Lp ℂ p μ →L[ℂ] Lp ℂ p μ}
    (hS : S ∈ Algebra.adjoin ℂ ({complexExt T} ∪
      Set.range (Lp.mulOp (𝕜 := ℂ) (E := ℂ) (p := p) (μ := μ)))) :
    ∃ P : ℝ[X], (∀ k, 0 ≤ P.coeff k) ∧
      ∀ f : Lp ℂ p μ, absLp (S f) ≤ Polynomial.aeval T P (absLp f) := by
  induction hS using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨a, rfl⟩
    · refine ⟨Polynomial.X, fun k ↦ by rw [Polynomial.coeff_X]; split_ifs <;> norm_num,
        fun f ↦ by simpa using absLp_complexExt_le hT f⟩
    · refine ⟨Polynomial.C ‖a‖, fun k ↦ by
        rw [Polynomial.coeff_C]; split_ifs; exacts [norm_nonneg a, le_rfl], fun f ↦ ?_⟩
      rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        ← Lp.coeFn_le]
      filter_upwards [coeFn_absLp (Lp.mulOp a f), Lp.coeFn_mulOp a f,
        Lp.coeFn_smul ‖a‖ (absLp f), coeFn_absLp f, Lp.ae_norm_le_norm_top a]
        with x h1 h2 h3 h4 h5
      rw [h1, h2, smul_eq_mul, norm_mul, h3, Pi.smul_apply, smul_eq_mul, h4]
      exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
  | algebraMap c =>
    refine ⟨Polynomial.C ‖c‖, fun k ↦ by
      rw [Polynomial.coeff_C]; split_ifs; exacts [norm_nonneg c, le_rfl], fun f ↦ ?_⟩
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_apply, smul_apply, one_apply_eq_self, one_apply_eq_self, absLp_smul]
  | add x y _ _ ihx ihy =>
    obtain ⟨Px, hPx, hbx⟩ := ihx
    obtain ⟨Py, hPy, hby⟩ := ihy
    refine ⟨Px + Py, fun k ↦ by rw [Polynomial.coeff_add]; exact add_nonneg (hPx k) (hPy k),
      fun f ↦ ?_⟩
    rw [map_add, add_apply, add_apply]
    exact (absLp_add_le (x f) (y f)).trans (add_le_add (hbx f) (hby f))
  | mul x y _ _ ihx ihy =>
    obtain ⟨Px, hPx, hbx⟩ := ihx
    obtain ⟨Py, hPy, hby⟩ := ihy
    refine ⟨Px * Py, fun k ↦ by
      rw [Polynomial.coeff_mul]
      exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hPx ij.1) (hPy ij.2), fun f ↦ ?_⟩
    rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    exact (hbx (y f)).trans ((isPositiveLinearMap_aeval hT hPx).monotone (hby f))

/-- **de Pagter's theorem (nonzero form, valid for all `1 ≤ p ≤ ∞` and arbitrary measures `μ`)**:
every nonzero compact ideal-irreducible positive operator `T` on `Lp ℝ p μ` has strictly positive
Gelfand spectral radius `0 < gelfandRadius T`. -/
theorem gelfandRadius_pos_of_isIdealIrreducible_of_ne_zero {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT_comp : IsCompactOperator T) (hT_irr : IsIdealIrreducible T) (hT0 : T ≠ 0) :
    0 < gelfandRadius T := by
  by_contra hnot
  have h_rad : gelfandRadius T = 0 := le_antisymm (not_lt.mp hnot) (gelfandRadius_nonneg T)
  let 𝒜 : Subalgebra ℂ (Lp ℂ p μ →L[ℂ] Lp ℂ p μ) :=
    Algebra.adjoin ℂ ({complexExt T} ∪ Set.range (Lp.mulOp (𝕜 := ℂ) (E := ℂ) (p := p) (μ := μ)))
  have h𝒜_trans : 𝒜.IsTransitive := by
    by_contra hnt; exact not_isIdealIrreducible_of_not_isTransitive hnt hT_irr
  obtain ⟨S, hS_mem, x₀, hx₀, hST⟩ :=
    h𝒜_trans.exists_mul_apply_eq_self_of_isCompactOperator
      (complexExt_isCompactOperator hT_comp) (complexExt_ne_zero hT0)
  obtain ⟨P, hP_nonneg, hP_bound⟩ := exists_poly_nonneg_absLp_le_of_mem_adjoin hT_irr.1 hS_mem
  let R : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := Polynomial.aeval T P * T
  have hP_pos : IsPositiveLinearMap (Polynomial.aeval T P) :=
    isPositiveLinearMap_aeval hT_irr.1 hP_nonneg
  have hR_pos : IsPositiveLinearMap R := fun u hu ↦ hP_pos (hT_irr.1 hu)
  have hstep : absLp x₀ ≤ R (absLp x₀) := by
    calc absLp x₀ = absLp (S (complexExt T x₀)) := by rw [hST]
      _ ≤ Polynomial.aeval T P (absLp (complexExt T x₀)) := hP_bound (complexExt T x₀)
      _ ≤ Polynomial.aeval T P (T (absLp x₀)) := hP_pos.monotone (absLp_complexExt_le hT_irr.1 x₀)
      _ = R (absLp x₀) := rfl
  have hiter : ∀ n : ℕ, absLp x₀ ≤ (R ^ n) (absLp x₀) := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hstep.trans (hR_pos.monotone ih)
  have hnorm_ge : ∀ n : ℕ, 1 ≤ ‖R ^ n‖ := fun n ↦ by
    have hle : ‖absLp x₀‖ ≤ ‖(R ^ n) (absLp x₀)‖ :=
      HasSolidNorm.solid (abs_le_abs_of_nonneg (absLp_nonneg x₀) (hiter n))
    have hmul : ‖x₀‖ ≤ ‖R ^ n‖ * ‖x₀‖ := by
      rw [norm_absLp] at hle
      exact hle.trans ((R ^ n).le_opNorm (absLp x₀) |>.trans_eq (by rw [norm_absLp]))
    exact le_of_mul_le_mul_right (by simpa using hmul) (norm_pos_iff.mpr hx₀)
  have hR_ge_one : 1 ≤ gelfandRadius R := by
    refine ge_of_tendsto (tendsto_gelfandRadius R) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [← Real.one_rpow (n : ℝ)⁻¹]
    exact Real.rpow_le_rpow zero_le_one (hnorm_ge n) (by positivity)
  have hcomm : Commute (Polynomial.aeval T P) T := by
    simpa using (Commute.all P Polynomial.X).map (Polynomial.aeval T).toMonoidHom
  have hR_le_zero : gelfandRadius R ≤ 0 := by
    calc gelfandRadius R = gelfandRadius (Polynomial.aeval T P * T) := rfl
      _ ≤ gelfandRadius (Polynomial.aeval T P) * gelfandRadius T := hcomm.gelfandRadius_mul_le
      _ = 0 := by rw [h_rad, mul_zero]
  linarith

/-- **de Pagter's theorem (measure-split form)**: on a sigma-finite measure space `(Ω, μ)`
admitting a measurable split `0 < μ A₀`, `0 < μ A₀ᶜ`, every compact ideal-irreducible positive
operator `T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` (`1 ≤ p ≤ ∞`) satisfies `0 < gelfandRadius T`. -/
theorem gelfandRadius_pos_of_isIdealIrreducible [SigmaFinite μ] {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hA₀ : ∃ A₀ : Set Ω, MeasurableSet A₀ ∧ 0 < μ A₀ ∧ 0 < μ A₀ᶜ)
    (hT_comp : IsCompactOperator T) (hT_irr : IsIdealIrreducible T) :
    0 < gelfandRadius T :=
  gelfandRadius_pos_of_isIdealIrreducible_of_ne_zero hT_comp hT_irr (hT_irr.ne_zero hA₀)

/-- **de Pagter's theorem (dimension form)**: on a sigma-finite measure space `(Ω, μ)` for which
`Lp ℝ p μ` (`1 ≤ p ≤ ∞`) is neither trivial nor one-dimensional, every compact ideal-irreducible
positive operator `T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` satisfies `0 < gelfandRadius T`. -/
theorem gelfandRadius_pos_of_isIdealIrreducible_of_finrank_ne_one [SigmaFinite μ]
    {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hnsub : ¬ Subsingleton (Lp ℝ p μ)) (hne1 : Module.finrank ℝ (Lp ℝ p μ) ≠ 1)
    (hT_comp : IsCompactOperator T) (hT_irr : IsIdealIrreducible T) :
    0 < gelfandRadius T :=
  gelfandRadius_pos_of_isIdealIrreducible_of_ne_zero hT_comp hT_irr
    (hT_irr.ne_zero_of_finrank_ne_one hnsub hne1)

/-- **de Pagter's dichotomy**: on a sigma-finite measure space `(Ω, μ)`, every compact
ideal-irreducible positive operator `T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` (`1 ≤ p ≤ ∞`) either has
strictly positive Gelfand spectral radius `0 < gelfandRadius T`, or `Ω` is a single atom of `μ`
and `T = 0`. -/
theorem gelfandRadius_pos_or_atom_and_eq_zero [SigmaFinite μ] {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT_comp : IsCompactOperator T) (hT_irr : IsIdealIrreducible T) :
    0 < gelfandRadius T ∨
      ((∀ A : Set Ω, MeasurableSet A → μ A = 0 ∨ μ Aᶜ = 0) ∧ T = 0) := by
  by_cases hT0 : T = 0
  · refine Or.inr ⟨fun A hA ↦ ?_, hT0⟩
    by_contra hnot; push Not at hnot
    exact hT_irr.ne_zero ⟨A, hA, pos_iff_ne_zero.mpr hnot.1, pos_iff_ne_zero.mpr hnot.2⟩ hT0
  · exact Or.inl (gelfandRadius_pos_of_isIdealIrreducible_of_ne_zero hT_comp hT_irr hT0)

end DePagter

/-! ### Part 4: Concrete `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

private lemma finiteDimensional_lp_count_fin (n : ℕ) :
    FiniteDimensional ℝ (Lp ℝ 2 (Measure.count : Measure (Fin n))) := by
  let eval : Lp ℝ 2 (Measure.count : Measure (Fin n)) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f i ↦ f i
      map_add' := fun f g ↦ funext fun i ↦
        (Measure.ae_count_iff.mp (Lp.coeFn_add f g)) i
      map_smul' := fun c f ↦ funext fun i ↦
        (Measure.ae_count_iff.mp (Lp.coeFn_smul c f)) i }
  exact FiniteDimensional.of_injective eval fun f g hfg ↦
    Lp.ext (Measure.ae_count_iff.mpr fun i ↦ congrFun hfg i)

private def finTwoBasis (i : Fin 2) : Lp ℝ 2 (Measure.count : Measure (Fin 2)) :=
  indicatorConstLp 2 (measurableSet_singleton i) (by simp) (1 : ℝ)

private lemma finTwoBasis_apply (i j : Fin 2) :
    finTwoBasis i j = if j = i then 1 else 0 := by
  have h := Measure.ae_count_iff.mp
    (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure (Fin 2)))
      (hs := measurableSet_singleton i) (hμs := by simp) (c := (1 : ℝ))) j
  simpa [finTwoBasis, Set.indicator_apply] using h

private def finTwoMatrixOp (a b c d : ℝ) :
    Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ] Lp ℝ 2 (Measure.count : Measure (Fin 2)) :=
  have : FiniteDimensional ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2))) :=
    finiteDimensional_lp_count_fin 2
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ (a * f 0 + b * f 1) • finTwoBasis 0 + (c * f 0 + d * f 1) • finTwoBasis 1
      map_add' := fun f g ↦ by
        have h := Measure.ae_count_iff.mp (Lp.coeFn_add f g)
        have h0 := h 0; have h1 := h 1
        simp only [Pi.add_apply] at h0 h1
        rw [h0, h1]; module
      map_smul' := fun r f ↦ by
        have h := Measure.ae_count_iff.mp (Lp.coeFn_smul r f)
        have h0 := h 0; have h1 := h 1
        simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
        rw [h0, h1]; dsimp only [RingHom.id_apply]; module }

private lemma finTwoMatrixOp_apply (a b c d : ℝ)
    (f : Lp ℝ 2 (Measure.count : Measure (Fin 2))) (i : Fin 2) :
    finTwoMatrixOp a b c d f i =
      if i = 0 then a * f 0 + b * f 1 else c * f 0 + d * f 1 := by
  have hadd := Measure.ae_count_iff.mp (Lp.coeFn_add
    ((a * f 0 + b * f 1) • finTwoBasis 0) ((c * f 0 + d * f 1) • finTwoBasis 1)) i
  have hs0 := Measure.ae_count_iff.mp (Lp.coeFn_smul (a * f 0 + b * f 1) (finTwoBasis 0)) i
  have hs1 := Measure.ae_count_iff.mp (Lp.coeFn_smul (c * f 0 + d * f 1) (finTwoBasis 1)) i
  change ((a * f 0 + b * f 1) • finTwoBasis 0 + (c * f 0 + d * f 1) • finTwoBasis 1 :
    Lp ℝ 2 (Measure.count : Measure (Fin 2))) i = _
  rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    finTwoBasis_apply, finTwoBasis_apply]
  fin_cases i <;> simp

private lemma finTwoMatrixOp_isPositiveLinearMap {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IsPositiveLinearMap (finTwoMatrixOp a b c d) := fun f hf ↦ by
  rw [← Lp.coeFn_nonneg, Filter.EventuallyLE, Measure.ae_count_iff] at hf ⊢
  have h0 : 0 ≤ f 0 := hf 0; have h1 : 0 ≤ f 1 := hf 1
  intro i; change 0 ≤ finTwoMatrixOp a b c d f i
  rw [finTwoMatrixOp_apply]; split_ifs <;> positivity

private lemma finTwo_zero_apply (i : Fin 2) :
    ((0 : Lp ℝ 2 (Measure.count : Measure (Fin 2))) : Fin 2 → ℝ) i = 0 :=
  Measure.ae_count_iff.mp (Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (Measure.count : Measure (Fin 2))) i

private lemma finTwo_mulOp_linftyIndicator_apply {A : Set (Fin 2)} (hA : MeasurableSet A)
    (f : Lp ℝ 2 (Measure.count : Measure (Fin 2))) (i : Fin 2) :
    (Lp.mulOp (E := ℝ) (p := (2 : ℝ≥0∞))
      (TauCeti.linftyIndicator (Measure.count : Measure (Fin 2)) A hA) f : Fin 2 → ℝ) i =
      A.indicator (fun _ ↦ (1 : ℝ)) i * f i := by
  have hm := Measure.ae_count_iff.mp (Lp.coeFn_mulOp (E := ℝ) (p := (2 : ℝ≥0∞))
    (TauCeti.linftyIndicator (Measure.count : Measure (Fin 2)) A hA) f) i
  have hI := Measure.ae_count_iff.mp
    (TauCeti.coeFn_linftyIndicator (μ := (Measure.count : Measure (Fin 2))) hA) i
  dsimp only at hm
  rw [hm, hI, smul_eq_mul]
  rfl

/-- Positive witness for de Pagter's theorem on the nontrivial space
`Lp ℝ 2 (Measure.count : Measure (Fin 2))`: the coordinate swap operator `[[0, 1], [1, 0]]` is
compact, ideal-irreducible, and has strictly positive Gelfand spectral radius. -/
theorem witness_dePagter_swap_finTwo :
    ∃ T : Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ]
        Lp ℝ 2 (Measure.count : Measure (Fin 2)),
      IsCompactOperator T ∧ IsIdealIrreducible T ∧ 0 < gelfandRadius T := by
  have : FiniteDimensional ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2))) :=
    finiteDimensional_lp_count_fin 2
  let T := finTwoMatrixOp 0 1 1 0
  have hT_comp : IsCompactOperator T := isCompactOperator_of_locallyCompactSpace_dom T
  have hT_irr : IsIdealIrreducible T := by
    rw [isIdealIrreducible_iff_forall_indicator (by simp)]
    refine ⟨finTwoMatrixOp_isPositiveLinearMap le_rfl zero_le_one zero_le_one le_rfl,
      fun A hA hμA hμAc hcomp ↦ ?_⟩
    obtain ⟨i, hi⟩ : A.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hμA
      exact lt_irrefl 0 hμA
    obtain ⟨j, hj⟩ : Aᶜ.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hμAc
      exact lt_irrefl 0 hμAc
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    have hf0 : Lp.mulOp (E := ℝ) (p := (2 : ℝ≥0∞))
        (TauCeti.linftyIndicator (Measure.count : Measure (Fin 2)) Aᶜ hA.compl)
        (T (Lp.mulOp (E := ℝ) (p := (2 : ℝ≥0∞))
          (TauCeti.linftyIndicator (Measure.count : Measure (Fin 2)) A hA) (finTwoBasis i))) = 0 :=
      DFunLike.congr_fun hcomp (finTwoBasis i)
    have hval := congrArg (fun g : Lp ℝ 2 (Measure.count : Measure (Fin 2)) ↦ g j) hf0
    rw [finTwo_mulOp_linftyIndicator_apply, Set.indicator_of_mem hj, one_mul, finTwo_zero_apply,
      show T = finTwoMatrixOp 0 1 1 0 from rfl, finTwoMatrixOp_apply,
      finTwo_mulOp_linftyIndicator_apply, finTwo_mulOp_linftyIndicator_apply,
      finTwoBasis_apply, finTwoBasis_apply] at hval
    fin_cases i <;> fin_cases j <;> simp_all
  have hsplit : ∃ A₀ : Set (Fin 2), MeasurableSet A₀ ∧
      0 < (Measure.count : Measure (Fin 2)) A₀ ∧ 0 < (Measure.count : Measure (Fin 2)) A₀ᶜ :=
    ⟨{0}, measurableSet_singleton 0, by simp, by
      have hc : ({0} : Set (Fin 2))ᶜ = {1} := by ext i; fin_cases i <;> simp
      rw [hc]; simp⟩
  exact ⟨T, hT_comp, hT_irr, gelfandRadius_pos_of_isIdealIrreducible hsplit hT_comp hT_irr⟩

/-- Negative witness on `Lp ℝ 2 (Measure.count : Measure (Fin 2))`: the coordinate projection
`[[1, 0], [0, 0]]` is positive, compact, and nonzero, yet not ideal-irreducible. -/
theorem witness_not_isIdealIrreducible_proj_finTwo :
    ∃ T : Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ]
        Lp ℝ 2 (Measure.count : Measure (Fin 2)),
      IsCompactOperator T ∧ IsPositiveLinearMap T ∧ T ≠ 0 ∧ ¬ IsIdealIrreducible T := by
  have : FiniteDimensional ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2))) :=
    finiteDimensional_lp_count_fin 2
  let T := finTwoMatrixOp 1 0 0 0
  have hT_comp : IsCompactOperator T := isCompactOperator_of_locallyCompactSpace_dom T
  have hT_pos : IsPositiveLinearMap T :=
    finTwoMatrixOp_isPositiveLinearMap zero_le_one le_rfl le_rfl le_rfl
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun L : Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ]
      Lp ℝ 2 (Measure.count : Measure (Fin 2)) ↦ (L (finTwoBasis 0) : Fin 2 → ℝ) 0) h0
    rw [show T = finTwoMatrixOp 1 0 0 0 from rfl, finTwoMatrixOp_apply, zero_apply,
      finTwo_zero_apply] at hval
    simp [finTwoBasis_apply] at hval
  have hT_not_irr : ¬ IsIdealIrreducible T := by
    rw [isIdealIrreducible_iff_forall_indicator (by simp)]
    intro ⟨_, hind⟩
    have hc : ({0} : Set (Fin 2))ᶜ = {1} := by ext i; fin_cases i <;> simp
    refine hind {0} (measurableSet_singleton 0) (by simp) (by rw [hc]; simp) ?_
    refine ContinuousLinearMap.ext fun f ↦ Lp.ext (Measure.ae_count_iff.mpr fun i ↦ ?_)
    change (Lp.mulOp (E := ℝ) (p := (2 : ℝ≥0∞))
      (TauCeti.linftyIndicator (Measure.count : Measure (Fin 2)) ({0} : Set (Fin 2))ᶜ
        (measurableSet_singleton 0).compl)
      (T (Lp.mulOp (E := ℝ) (p := (2 : ℝ≥0∞))
        (TauCeti.linftyIndicator (Measure.count : Measure (Fin 2)) {0}
          (measurableSet_singleton 0)) f)) : Fin 2 → ℝ) i = (0 : Lp ℝ 2 Measure.count) i
    rw [finTwo_mulOp_linftyIndicator_apply, finTwo_zero_apply,
      show T = finTwoMatrixOp 1 0 0 0 from rfl, finTwoMatrixOp_apply]
    fin_cases i <;> simp
  exact ⟨T, hT_comp, hT_pos, hT_ne, hT_not_irr⟩

/-- Sharpness witness for ideal-irreducibility in de Pagter's theorem on
`Lp ℝ 2 (Measure.count : Measure (Fin 2))`: the nilpotent shift `[[0, 1], [0, 0]]` is positive,
compact, and nonzero, yet not ideal-irreducible and has `gelfandRadius T = 0`. -/
theorem witness_reducible_nilpotent_finTwo :
    ∃ T : Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ]
        Lp ℝ 2 (Measure.count : Measure (Fin 2)),
      IsCompactOperator T ∧ IsPositiveLinearMap T ∧ T ≠ 0 ∧
        ¬ IsIdealIrreducible T ∧ gelfandRadius T = 0 := by
  have : FiniteDimensional ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2))) :=
    finiteDimensional_lp_count_fin 2
  let T := finTwoMatrixOp 0 1 0 0
  have hT_comp : IsCompactOperator T := isCompactOperator_of_locallyCompactSpace_dom T
  have hT_pos : IsPositiveLinearMap T :=
    finTwoMatrixOp_isPositiveLinearMap le_rfl zero_le_one le_rfl le_rfl
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun L : Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ]
      Lp ℝ 2 (Measure.count : Measure (Fin 2)) ↦ (L (finTwoBasis 1) : Fin 2 → ℝ) 0) h0
    rw [show T = finTwoMatrixOp 0 1 0 0 from rfl, finTwoMatrixOp_apply, zero_apply,
      finTwo_zero_apply] at hval
    simp [finTwoBasis_apply] at hval
  have hT_sq : T ^ 2 = 0 :=
    ContinuousLinearMap.ext fun f ↦ Lp.ext (Measure.ae_count_iff.mpr fun i ↦ by
      change (T (T f) : Fin 2 → ℝ) i = (0 : Lp ℝ 2 Measure.count) i
      rw [finTwo_zero_apply, show T = finTwoMatrixOp 0 1 0 0 from rfl, finTwoMatrixOp_apply]
      fin_cases i <;> simp [finTwoMatrixOp_apply])
  have hrad : gelfandRadius T = 0 := sq_eq_zero_iff.mp <| by
    rw [← gelfandRadius_pow_of_ne_zero T (by norm_num : (2 : ℕ) ≠ 0), hT_sq, gelfandRadius_zero]
  have hT_not_irr : ¬ IsIdealIrreducible T := fun hirr ↦ by
    linarith [gelfandRadius_pos_of_isIdealIrreducible_of_ne_zero hT_comp hirr hT_ne]
  exact ⟨T, hT_comp, hT_pos, hT_ne, hT_not_irr, hrad⟩

/-- Sharpness witness for the non-atomicity (`dim ≠ 1` / `T ≠ 0`) hypothesis in de Pagter's
theorem: on the one-dimensional space `Lp ℝ 2 (Measure.count : Measure (Fin 1))`, the zero
operator is compact and ideal-irreducible, yet has `gelfandRadius 0 = 0`. -/
theorem witness_zero_isIdealIrreducible_finOne :
    ∃ T : Lp ℝ 2 (Measure.count : Measure (Fin 1)) →L[ℝ]
        Lp ℝ 2 (Measure.count : Measure (Fin 1)),
      IsCompactOperator T ∧ IsIdealIrreducible T ∧ gelfandRadius T = 0 := by
  have : FiniteDimensional ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 1))) :=
    finiteDimensional_lp_count_fin 1
  refine ⟨0, isCompactOperator_of_locallyCompactSpace_dom 0, ?_, gelfandRadius_zero⟩
  rw [isIdealIrreducible_iff_forall_indicator (by simp)]
  refine ⟨fun _ _ ↦ le_rfl, fun A _ hμA hμAc _ ↦ ?_⟩
  obtain ⟨i, hi⟩ : A.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hμA
    exact lt_irrefl 0 hμA
  obtain ⟨j, hj⟩ : Aᶜ.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hμAc
    exact lt_irrefl 0 hμAc
  exact hj (Subsingleton.elim i j ▸ hi)

end Witnesses

end MeasureTheory.Lp
