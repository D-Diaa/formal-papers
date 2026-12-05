/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SimsTrichotomy.Basic
public import PaperLib.Analysis.FunctionSpace.UniformLocalLp.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Uniformly Local Grid Characterization and Behrndt–Schmitz–Trunk Energy Interpolation

Unit-grid characterizations of `PaperLib.MeasureTheory.MemUlocLp` on `[a, ∞)` and the
Behrndt–Schmitz–Trunk `H¹` and potential-energy interpolation theorem for `v'' = Q v` on `[a, ∞)`,
verified under standard Lean axioms (`EnergyInterpolation.tex` labels
`sec:ode-sims-energy-interpolation`, `prop:ode-sims-uloc-grid`, `lem:ode-sims-bst-cell-bounds`,
`thm:ode-sims-behrndt-schmitz-trunk`, `prop:ode-sims-energy-witnesses`).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace ODE

section UniformLocalGrid
variable {E : Type*} [NormedAddCommGroup E]

private lemma integrableOn_Icc_Ici {a α β : ℝ} {Q : ℝ → E}
    (hQ : LocallyIntegrableOn Q (Ici a) volume) (haα : a ≤ α) : IntegrableOn Q (Icc α β) volume :=
  hQ.integrableOn_compact_subset (fun _ hx ↦ haα.trans hx.1) isCompact_Icc

private lemma setLIntegral_enorm_Icc_eq {α β : ℝ} {Q : ℝ → E} (hαβ : α ≤ β)
    (hQ : IntegrableOn Q (Icc α β) volume) :
    ∫⁻ t in Icc α β, ‖Q t‖ₑ ∂volume = ENNReal.ofReal (∫ t in α..β, ‖Q t‖) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le hαβ,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hQ.mono_set Ioc_subset_Icc_self)]

private lemma setIntegral_norm_mono {f : ℝ → E} {s t : Set ℝ}
    (ht : IntegrableOn (fun x ↦ ‖f x‖) t volume) (hst : s ⊆ t) :
    ∫ x in s, ‖f x‖ ≤ ∫ x in t, ‖f x‖ :=
  setIntegral_mono_set ht (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (ae_of_all _ fun _ hx ↦ hst hx)

private lemma setIntegral_norm_le_add_of_subset_union {f : ℝ → E} {s u v : Set ℝ}
    (hu : MeasurableSet u) (hv : MeasurableSet v) (hu_int : IntegrableOn (fun x ↦ ‖f x‖) u volume)
    (hv_int : IntegrableOn (fun x ↦ ‖f x‖) v volume) (hcov : s ⊆ u ∪ v) :
    ∫ x in s, ‖f x‖ ≤ (∫ x in u, ‖f x‖) + ∫ x in v, ‖f x‖ := by
  refine (setIntegral_norm_mono (hu_int.union hv_int) hcov).trans ?_
  rw [← union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (hv.diff hu)
    hu_int (hv_int.mono_set sdiff_subset)]
  exact add_le_add le_rfl (setIntegral_norm_mono hv_int sdiff_subset)

private lemma lintegral_enorm_indicator_Ici (a : ℝ) (Q : ℝ → E) (s : Set ℝ) :
    ∫⁻ t in s, ‖(Ici a).indicator Q t‖ₑ ∂volume = ∫⁻ t in s ∩ Ici a, ‖Q t‖ₑ ∂volume := by
  rw [show (fun t ↦ ‖(Ici a).indicator Q t‖ₑ) = (Ici a).indicator (fun t ↦ ‖Q t‖ₑ) by
      ext t; by_cases ht : t ∈ Ici a <;> simp [ht],
    setLIntegral_indicator measurableSet_Ici, inter_comm]

/-- Quantitative radius-`1` uniformly local `L^1` upper bound from `ℕ`-grid unit cells. -/
theorem eUlocLpNorm_indicator_Ici_le_of_forall_intervalIntegral_le {a M : ℝ} {Q : ℝ → E}
    (hQ : LocallyIntegrableOn Q (Ici a) volume)
    (hM : ∀ n : ℕ, ∫ t in a + (n : ℝ)..a + (n : ℝ) + 1, ‖Q t‖ ≤ M) :
    PaperLib.MeasureTheory.eUlocLpNorm volume 1 1 ((Ici a).indicator Q) ≤
      ENNReal.ofReal (3 * M) := by
  refine PaperLib.MeasureTheory.eUlocLpNorm_le_iff.mpr fun x ↦ ?_
  rw [eLpNorm_one_eq_lintegral_eNorm (((aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr
    hQ.aestronglyMeasurable).restrict), lintegral_enorm_indicator_Ici]
  by_cases hxa : x + 1 < a
  · have hemp : closedBall x 1 ∩ Ici a = ∅ := eq_empty_iff_forall_notMem.mpr fun t ⟨ht1, ht2⟩ ↦
      by rw [mem_closedBall, Real.dist_eq, abs_le] at ht1; linarith [mem_Ici.mp ht2]
    simp [hemp]
  push Not at hxa; let u : ℝ := max (x - 1) a; let k₀ : ℕ := Nat.floor (u - a)
  let cell : ℕ → Set ℝ := fun n ↦ Icc (a + (n : ℝ)) (a + (n : ℝ) + 1)
  have hcov : closedBall x 1 ∩ Ici a ⊆ ⋃ j : Fin 3, cell (k₀ + j.1) := fun t ⟨ht1, ht2⟩ ↦ by
    rw [mem_closedBall, Real.dist_eq, abs_le] at ht1
    have h1 : a + (k₀ : ℝ) ≤ u := by
      linarith [Nat.floor_le (sub_nonneg.mpr (le_max_right (x - 1) a))]
    have htu : u ≤ t := max_le (by linarith) ht2
    have htu2 : t < a + (k₀ : ℝ) + 3 := by
      linarith [le_max_left (x - 1) a, Nat.lt_floor_add_one (u - a)]
    have hj0 : 0 ≤ t - (a + (k₀ : ℝ)) := by linarith
    refine mem_iUnion.mpr ⟨⟨Nat.floor (t - (a + (k₀ : ℝ))),
      (Nat.floor_lt hj0).mpr (by norm_num; linarith)⟩, ?_, ?_⟩ <;> push_cast
    · linarith [Nat.floor_le hj0]
    · linarith [Nat.lt_floor_add_one (t - (a + (k₀ : ℝ)))]
  have hcell : ∀ n : ℕ, ∫⁻ t in cell n, ‖Q t‖ₑ ∂volume ≤ ENNReal.ofReal M := fun n ↦ by
    rw [setLIntegral_enorm_Icc_eq (by linarith)
      (integrableOn_Icc_Ici hQ (by linarith [Nat.cast_nonneg (α := ℝ) n]))]
    exact ENNReal.ofReal_le_ofReal (hM n)
  refine (((lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans_eq
    (tsum_fintype _))).trans (Finset.sum_le_sum fun j _ ↦ hcell (k₀ + j.1))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast 3, Nat.cast_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Unit-grid characterization of `L^1_uloc` on `[a, ∞)` at radius `1`**. -/
theorem memUlocLp_indicator_Ici_iff_forall_intervalIntegral_le {a : ℝ} {Q : ℝ → E}
    (hQ : LocallyIntegrableOn Q (Ici a) volume) :
    PaperLib.MeasureTheory.MemUlocLp volume 1 1 ((Ici a).indicator Q) ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∫ t in a + (n : ℝ)..a + (n : ℝ) + 1, ‖Q t‖ ≤ M := by
  refine ⟨fun hmem ↦ ⟨(PaperLib.MeasureTheory.eUlocLpNorm volume 1 1 ((Ici a).indicator Q)).toReal,
    ENNReal.toReal_nonneg, fun n ↦
      (ENNReal.ofReal_le_iff_le_toReal hmem.eUlocLpNorm_ne_top).mp ?_⟩, fun ⟨M, _, hM⟩ ↦
    ⟨(aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr hQ.aestronglyMeasurable,
      (eUlocLpNorm_indicator_Ici_le_of_forall_intervalIntegral_le hQ hM).trans_lt
        ENNReal.ofReal_lt_top⟩⟩
  have hsub : Icc (a + (n : ℝ)) (a + (n : ℝ) + 1) ⊆
      closedBall (a + (n : ℝ) + 1 / 2) 1 ∩ Ici a := fun t ht ↦
    ⟨mem_closedBall.mpr (by rw [Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]),
      mem_Ici.mpr (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])⟩
  refine ((setLIntegral_enorm_Icc_eq (by linarith)
    (integrableOn_Icc_Ici hQ (by linarith [Nat.cast_nonneg (α := ℝ) n]))).symm.trans_le
    (lintegral_mono_set hsub)).trans ?_
  rw [← lintegral_enorm_indicator_Ici, ← eLpNorm_one_eq_lintegral_eNorm
    (((aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr
      hQ.aestronglyMeasurable).restrict)]
  exact PaperLib.MeasureTheory.le_eUlocLpNorm _

/-- **Positive-radius unit-grid characterization of `L^1_uloc` on `[a, ∞)`** for any `0 < R`. -/
theorem memUlocLp_indicator_Ici_iff_forall_intervalIntegral_le_of_pos {a R : ℝ} (hR : 0 < R)
    {Q : ℝ → E} (hQ : LocallyIntegrableOn Q (Ici a) volume) :
    PaperLib.MeasureTheory.MemUlocLp volume R 1 ((Ici a).indicator Q) ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∫ t in a + (n : ℝ)..a + (n : ℝ) + 1, ‖Q t‖ ≤ M :=
  (PaperLib.MeasureTheory.memUlocLp_iff_of_pos_radius (μ := (volume : Measure ℝ))
    le_rfl hR zero_lt_one).trans (memUlocLp_indicator_Ici_iff_forall_intervalIntegral_le hQ)

/-- Bridge between `ℤ`-indexed and `ℕ`-indexed unit-cell uniform boundedness on `[a, ∞)`. -/
theorem bddAbove_range_setIntegral_Icc_inter_Ici_iff_forall_intervalIntegral_le {a : ℝ}
    {Q : ℝ → E} (hQ : LocallyIntegrableOn Q (Ici a) volume) :
    BddAbove (Set.range fun n : ℤ ↦ ∫ t in (Icc (n : ℝ) ((n : ℝ) + 1) ∩ Ici a), ‖Q t‖) ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∫ t in a + (n : ℝ)..a + (n : ℝ) + 1, ‖Q t‖ ≤ M := by
  have hint_Z : ∀ k : ℤ, IntegrableOn (fun t ↦ ‖Q t‖) (Icc (k : ℝ) ((k : ℝ) + 1) ∩ Ici a)
      volume := fun k ↦ (hQ.integrableOn_compact_subset inter_subset_right
    (isCompact_Icc.inter_right isClosed_Ici)).norm
  have hint_N : ∀ n : ℕ, IntegrableOn (fun t ↦ ‖Q t‖) (Icc (a + (n : ℝ)) (a + (n : ℝ) + 1))
      volume := fun n ↦ (integrableOn_Icc_Ici hQ (by linarith [Nat.cast_nonneg (α := ℝ) n])).norm
  have hneq : ∀ m : ℕ, ∫ t in Icc (a + (m : ℝ)) (a + (m : ℝ) + 1), ‖Q t‖ =
      ∫ t in a + (m : ℝ)..a + (m : ℝ) + 1, ‖Q t‖ := fun m ↦ by
    rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hmZ : ∀ {u v : ℝ}, MeasurableSet (Icc u v ∩ Ici a) :=
    measurableSet_Icc.inter measurableSet_Ici
  constructor
  · rintro ⟨B, hB⟩
    have hB0 : 0 ≤ B := (setIntegral_nonneg hmZ fun _ _ ↦ norm_nonneg _).trans (hB ⟨0, rfl⟩)
    refine ⟨2 * B, by linarith, fun n ↦ ?_⟩; let m : ℤ := Int.floor (a + (n : ℝ))
    have hcov : Icc (a + (n : ℝ)) (a + (n : ℝ) + 1) ⊆ (Icc (m : ℝ) ((m : ℝ) + 1) ∩ Ici a) ∪
        (Icc ((m + 1 : ℤ) : ℝ) (((m + 1 : ℤ) : ℝ) + 1) ∩ Ici a) := fun t ht ↦ by
      have hta : a ≤ t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
      by_cases htm : t ≤ (m : ℝ) + 1
      · exact Or.inl ⟨⟨(Int.floor_le _).trans ht.1, htm⟩, hta⟩
      · push Not at htm; refine Or.inr ⟨⟨?_, ?_⟩, hta⟩ <;> push_cast <;>
          linarith [ht.2, Int.lt_floor_add_one (a + (n : ℝ))]
    rw [← hneq n]
    exact (setIntegral_norm_le_add_of_subset_union hmZ hmZ (hint_Z m) (hint_Z (m + 1))
      hcov).trans (by linarith [hB ⟨m, rfl⟩, hB ⟨m + 1, rfl⟩])
  · rintro ⟨M, _, hM⟩; refine ⟨2 * M, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only
    let n : ℕ := Nat.floor (max ((k : ℝ) - a) 0)
    have hn_le : a + (n : ℝ) ≤ max (k : ℝ) a := by
      have hmax : max ((k : ℝ) - a) 0 + a = max (k : ℝ) a := by
        simpa [sub_add_cancel] using (max_add_add_right ((k : ℝ) - a) 0 a).symm
      linarith [Nat.floor_le (le_max_right ((k : ℝ) - a) 0)]
    have hk_lt : (k : ℝ) < a + (n : ℝ) + 1 :=
      by linarith [le_max_left ((k : ℝ) - a) 0, Nat.lt_floor_add_one (max ((k : ℝ) - a) 0)]
    have hcov : Icc (k : ℝ) ((k : ℝ) + 1) ∩ Ici a ⊆ Icc (a + (n : ℝ)) (a + (n : ℝ) + 1) ∪
        Icc (a + ((n + 1 : ℕ) : ℝ)) (a + ((n + 1 : ℕ) : ℝ) + 1) := fun t ⟨ht1, ht2⟩ ↦ by
      have hat : a + (n : ℝ) ≤ t := hn_le.trans (max_le ht1.1 ht2)
      by_cases htn : t ≤ a + (n : ℝ) + 1
      · exact Or.inl ⟨hat, htn⟩
      · push Not at htn; refine Or.inr ⟨?_, ?_⟩ <;> push_cast <;> linarith [ht1.2]
    exact (setIntegral_norm_le_add_of_subset_union measurableSet_Icc measurableSet_Icc
      (hint_N n) (hint_N (n + 1)) hcov).trans
      (by linarith [hneq n ▸ hM n, hneq (n + 1) ▸ hM (n + 1)])

/-- Equivalence between `MemUlocLp volume 1 1 ((Ici a).indicator Q)` and `ℤ`-grid bounds. -/
theorem memUlocLp_indicator_Ici_iff_bddAbove_range_int {a : ℝ} {Q : ℝ → E}
    (hQ : LocallyIntegrableOn Q (Ici a) volume) :
    PaperLib.MeasureTheory.MemUlocLp volume 1 1 ((Ici a).indicator Q) ↔
      BddAbove (Set.range fun n : ℤ ↦ ∫ t in (Icc (n : ℝ) ((n : ℝ) + 1) ∩ Ici a), ‖Q t‖) :=
  (memUlocLp_indicator_Ici_iff_forall_intervalIntegral_le hQ).trans
    (bddAbove_range_setIntegral_Icc_inter_Ici_iff_forall_intervalIntegral_le hQ).symm
end UniformLocalGrid

section BehrndtSchmitzTrunk

private lemma intervalIntegral_le_sqrt_mul_sqrt_sq {c d : ℝ} {f : ℝ → ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc c d)) :
    ∫ t in c..d, f t ≤ Real.sqrt (d - c) * Real.sqrt (∫ t in c..d, f t ^ 2) := by
  rcases hcd.eq_or_lt with rfl | hlt
  · simp
  let L : ℝ := d - c; have hL : 0 < L := sub_pos.mpr hlt
  let I : ℝ := ∫ t in c..d, f t; let k : ℝ := I / L
  have hf_int := hf.intervalIntegrable_of_Icc (μ := volume) hcd
  have hf2_int : IntervalIntegrable (fun t ↦ f t ^ 2) volume c d :=
    (hf.pow 2).intervalIntegrable_of_Icc (μ := volume) hcd
  have h0 : 0 ≤ ∫ t in c..d, (f t - k) ^ 2 :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _
  rw [show (fun t ↦ (f t - k) ^ 2) = fun t ↦ (f t ^ 2 - (2 * k) * f t) + k ^ 2 by ext; ring,
    intervalIntegral.integral_add (hf2_int.sub (hf_int.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hf2_int (hf_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h0
  have hsq : I ^ 2 ≤ L * ∫ t in c..d, f t ^ 2 := by
    have hmul := mul_nonneg hL.le h0
    have heq : L * ((∫ t in c..d, f t ^ 2) - 2 * k * I + (d - c) * k ^ 2) =
        L * (∫ t in c..d, f t ^ 2) - I ^ 2 := by dsimp only [k, I, L]; field_simp [hL.ne']; ring
    linarith
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_mul hL.le _)

private lemma const_le_add_avg_mul {c d : ℝ} (A C₀ B : ℝ) {f : ℝ → ℝ} (hcd : c < d)
    (hf : ContinuousOn f (Icc c d)) (hpt : ∀ x ∈ Icc c d, A ≤ C₀ + B * f x) :
    A ≤ C₀ + (B / (d - c)) * ∫ x in c..d, f x := by
  have hlen : 0 < d - c := sub_pos.mpr hcd
  have hf_int := hf.intervalIntegrable_of_Icc (μ := volume) hcd.le
  have hint := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
    (intervalIntegrable_const.add (hf_int.const_mul B)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hf_int.const_mul B),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hint
  exact ((le_div_iff₀' hlen).mpr hint).trans_eq (by field_simp [hlen.ne'])

private lemma sub_eq_intervalIntegral_of_pair {a α β : ℝ} {Q v v₁ : ℝ → ℂ}
    (hQ : LocallyIntegrableOn Q (Ici a) volume) (hv : IsComplexQuasiDerivPairOn 1 Q 0 a ⊤ v v₁)
    (haα : a ≤ α) (hαβ : α ≤ β) {τ t : ℝ} (hτ : τ ∈ Icc α β) (ht : t ∈ Icc α β) :
    v t - v τ = (∫ s in τ..t, v₁ s) ∧ v₁ t - v₁ τ = ∫ s in τ..t, Q s * v s := by
  have hβ : β ∈ sturmInterval a ⊤ := mem_sturmInterval.mpr ⟨haα.trans hαβ, WithTop.coe_lt_top _⟩
  have heq_t := hv.eq_add_intervalIntegral hβ ⟨haα.trans ht.1, ht.2⟩
  have heq_τ := hv.eq_add_intervalIntegral hβ ⟨haα.trans hτ.1, hτ.2⟩
  have hsub : Icc a β ⊆ Ici a := fun _ hs ↦ hs.1
  have hv₁_int : IntegrableOn v₁ (Icc a β) volume :=
    ((sturmInterval_top a ▸ hv.continuousOn_snd).mono hsub).integrableOn_Icc
  have hQv_int : IntegrableOn (fun s ↦ Q s * v s) (Icc a β) volume :=
    (hQ.integrableOn_compact_subset hsub isCompact_Icc).mul_continuousOn
      ((sturmInterval_top a ▸ hv.continuousOn_fst).mono hsub) isCompact_Icc
  have h_τ := uIcc_subset_Icc ⟨le_rfl, haα.trans hαβ⟩ ⟨haα.trans hτ.1, hτ.2⟩
  have h_τt := uIcc_subset_Icc ⟨haα.trans hτ.1, hτ.2⟩ ⟨haα.trans ht.1, ht.2⟩
  have hadj : ∀ {g : ℝ → ℂ} {c : ℂ}, IntegrableOn g (Icc a β) volume →
      (c + ∫ s in a..t, g s) - (c + ∫ s in a..τ, g s) = ∫ s in τ..t, g s := fun hg ↦ by
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set h_τ).intervalIntegrable (hg.mono_set h_τt).intervalIntegrable,
      add_sub_cancel_left]
  have h1t : v t = v a + ∫ s in a..t, v₁ s := by simpa [Pi.one_apply] using heq_t.1
  have h1τ : v τ = v a + ∫ s in a..τ, v₁ s := by simpa [Pi.one_apply] using heq_τ.1
  have h2t : v₁ t = v₁ a + ∫ s in a..t, Q s * v s := by simpa [Pi.zero_apply] using heq_t.2
  have h2τ : v₁ τ = v₁ a + ∫ s in a..τ, Q s * v s := by simpa [Pi.zero_apply] using heq_τ.2
  exact ⟨h1t ▸ h1τ ▸ hadj hv₁_int, h2t ▸ h2τ ▸ hadj hQv_int⟩

private lemma norm_sub_snd_le_of_pair {a α β : ℝ} {Q v v₁ : ℝ → ℂ}
    (hQ : LocallyIntegrableOn Q (Ici a) volume) (hv : IsComplexQuasiDerivPairOn 1 Q 0 a ⊤ v v₁)
    (haα : a ≤ α) (hαβ : α ≤ β) {τ t : ℝ} (hτ : τ ∈ Icc α β) (ht : t ∈ Icc α β) :
    ‖v₁ t - v₁ τ‖ ≤ (∫ s in α..β, ‖Q s‖) * sSup ((fun s ↦ ‖v s‖) '' Icc α β) := by
  let V : ℝ := sSup ((fun s ↦ ‖v s‖) '' Icc α β)
  have hsub : Icc α β ⊆ Ici a := fun _ hs ↦ haα.trans hs.1
  have hv_c : ContinuousOn v (Icc α β) := (sturmInterval_top a ▸ hv.continuousOn_fst).mono hsub
  have hv_le : ∀ s ∈ Icc α β, ‖v s‖ ≤ V := fun s hs ↦
    le_csSup (isCompact_Icc.image_of_continuousOn hv_c.norm).bddAbove ⟨s, hs, rfl⟩
  have hV0 : 0 ≤ V := (norm_nonneg (v α)).trans (hv_le α (left_mem_Icc.mpr hαβ))
  have hQ_int : IntegrableOn (fun s ↦ ‖Q s‖) (Icc α β) volume :=
    (hQ.integrableOn_compact_subset hsub isCompact_Icc).norm
  suffices hbd : ∀ {u w : ℝ}, u ∈ Icc α β → w ∈ Icc α β → u ≤ w →
      ‖v₁ w - v₁ u‖ ≤ (∫ s in α..β, ‖Q s‖) * V from
    (le_total τ t).elim (hbd hτ ht) fun htτ ↦ norm_sub_rev (v₁ t) (v₁ τ) ▸ hbd ht hτ htτ
  intro u w hu hw huw; rw [(sub_eq_intervalIntegral_of_pair hQ hv haα hαβ hu hw).2]
  have hsub_uw : uIcc u w ⊆ Icc α β := by rw [uIcc_of_le huw]; exact Icc_subset_Icc hu.1 hw.2
  have hQv_int : IntervalIntegrable (fun s ↦ Q s * v s) volume u w :=
    ((hQ.integrableOn_compact_subset hsub isCompact_Icc).mul_continuousOn
      hv_c isCompact_Icc).mono_set hsub_uw |>.intervalIntegrable
  refine ((intervalIntegral.norm_integral_le_integral_norm huw).trans
    (intervalIntegral.integral_mono_on huw hQv_int.norm
      ((hQ_int.mono_set hsub_uw).intervalIntegrable.mul_const V) fun s hs ↦
        norm_mul (Q s) (v s) ▸ mul_le_mul_of_nonneg_left
          (hv_le s ⟨hu.1.trans hs.1, hs.2.trans hw.2⟩) (norm_nonneg _))).trans ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le huw,
    intervalIntegral.integral_of_le hαβ]
  exact mul_le_mul_of_nonneg_right (setIntegral_norm_mono
    (hQ_int.mono_set Ioc_subset_Icc_self) (Ioc_subset_Ioc hu.1 hw.2)) hV0

/-- **Compact-cell pointwise quasi-derivative supremum bound** on `[α, β] ⊆ [a, ∞)`. -/
theorem norm_snd_le_of_isComplexQuasiDerivPairOn_Icc {a α β : ℝ} {Q v v₁ : ℝ → ℂ}
    (hQ : LocallyIntegrableOn Q (Ici a) volume) (hv : IsComplexQuasiDerivPairOn 1 Q 0 a ⊤ v v₁)
    (haα : a ≤ α) (hαβ : α < β) {t : ℝ} (ht : t ∈ Icc α β) :
    ‖v₁ t‖ ≤ (6 * Real.sqrt 3 / ((β - α) * Real.sqrt (β - α))) *
        Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2) +
      (∫ s in α..β, ‖Q s‖) * sSup ((fun s ↦ ‖v s‖) '' Icc α β) := by
  let L : ℝ := β - α; have hL : 0 < L := sub_pos.mpr hαβ
  let M_J : ℝ := ∫ s in α..β, ‖Q s‖; let V : ℝ := sSup ((fun s ↦ ‖v s‖) '' Icc α β)
  have hsub_aβ : Icc α β ⊆ Ici a := fun _ hs ↦ haα.trans hs.1
  have hv_c : ContinuousOn v (Icc α β) := (sturmInterval_top a ▸ hv.continuousOn_fst).mono hsub_aβ
  have hv₁_c : ContinuousOn v₁ (Icc α β) :=
    (sturmInterval_top a ▸ hv.continuousOn_snd).mono hsub_aβ
  have hpt : ∀ x₁ ∈ Icc α (α + L / 3), ∀ x₂ ∈ Icc (β - L / 3) β,
      ‖v₁ t‖ ≤ (3 / L) * (‖v x₁‖ + ‖v x₂‖) + M_J * V := fun x₁ hx₁ x₂ hx₂ ↦ by
    have hx₁_J : x₁ ∈ Icc α β := ⟨hx₁.1, hx₁.2.trans (by linarith)⟩
    have hx₂_J : x₂ ∈ Icc α β := ⟨(by linarith : α ≤ β - L / 3).trans hx₂.1, hx₂.2⟩
    have hgap : L / 3 ≤ x₂ - x₁ := by have : L = β - α := rfl; linarith [hx₁.2, hx₂.1]
    have hx₁₂ : x₁ ≤ x₂ := by linarith
    have hgap_pos : 0 < x₂ - x₁ := lt_of_lt_of_le (by positivity) hgap
    have hsub₁₂ := Icc_subset_Icc hx₁_J.1 hx₂_J.2
    have hrepr : ((x₂ - x₁ : ℝ) : ℂ) * v₁ t = (v x₂ - v x₁) + ∫ τ in x₁..x₂, (v₁ t - v₁ τ) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((hv₁_c.mono hsub₁₂).intervalIntegrable_of_Icc (μ := volume) hx₁₂),
        intervalIntegral.integral_const, Complex.real_smul,
        ← (sub_eq_intervalIntegral_of_pair hQ hv haα hαβ.le hx₁_J hx₂_J).1]; ring
    have hint_diff : ∫ τ in x₁..x₂, ‖v₁ t - v₁ τ‖ ≤ (x₂ - x₁) * (M_J * V) :=
      (intervalIntegral.integral_mono_on hx₁₂
        (((continuousOn_const.sub (hv₁_c.mono hsub₁₂)).norm).intervalIntegrable_of_Icc
          (μ := volume) hx₁₂)
        intervalIntegrable_const fun τ hτ ↦ norm_sub_snd_le_of_pair hQ hv haα hαβ.le
          ⟨hx₁_J.1.trans hτ.1, hτ.2.trans hx₂_J.2⟩ ht).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul])
    have h_ineq : (x₂ - x₁) * ‖v₁ t‖ ≤ (‖v x₁‖ + ‖v x₂‖) + (x₂ - x₁) * (M_J * V) := by
      have h3 : ‖∫ τ in x₁..x₂, (v₁ t - v₁ τ)‖ ≤ ∫ τ in x₁..x₂, ‖v₁ t - v₁ τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx₁₂
      have hnorm : ‖((x₂ - x₁ : ℝ) : ℂ) * v₁ t‖ = (x₂ - x₁) * ‖v₁ t‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgap_pos.le]
      linarith [hnorm ▸ hrepr ▸ norm_add_le (v x₂ - v x₁) (∫ τ in x₁..x₂, (v₁ t - v₁ τ)),
        norm_sub_le (v x₂) (v x₁)]
    have hdiv1 := (le_div_iff₀' hgap_pos).mpr h_ineq
    rw [add_div, mul_div_cancel_left₀ _ hgap_pos.ne'] at hdiv1
    linarith [(div_le_div_of_nonneg_left (by positivity : 0 ≤ ‖v x₁‖ + ‖v x₂‖)
      (by positivity) hgap).trans_eq (by field_simp : (‖v x₁‖ + ‖v x₂‖) / (L / 3) =
        (3 / L) * (‖v x₁‖ + ‖v x₂‖))]
  have havg₁ : ∀ x₂ ∈ Icc (β - L / 3) β,
      ‖v₁ t‖ ≤ (9 / L ^ 2) * (∫ x₁ in α..α + L / 3, ‖v x₁‖) + (3 / L) * ‖v x₂‖ + M_J * V :=
    fun x₂ hx₂ ↦ (const_le_add_avg_mul ‖v₁ t‖ ((3 / L) * ‖v x₂‖ + M_J * V) (3 / L)
      (by linarith : α < α + L / 3) ((hv_c.mono (Icc_subset_Icc_right (by linarith))).norm)
      fun x₁ hx₁ ↦ by linarith [hpt x₁ hx₁ x₂ hx₂]).trans_eq <| by
        rw [show α + L / 3 - α = L / 3 by ring]; field_simp [hL.ne']; ring
  have havg₂ : ‖v₁ t‖ ≤ (9 / L ^ 2) * (∫ x₁ in α..α + L / 3, ‖v x₁‖) +
      (9 / L ^ 2) * (∫ x₂ in β - L / 3..β, ‖v x₂‖) + M_J * V :=
    (const_le_add_avg_mul ‖v₁ t‖ ((9 / L ^ 2) * (∫ x₁ in α..α + L / 3, ‖v x₁‖) + M_J * V)
      (3 / L) (by linarith : β - L / 3 < β) ((hv_c.mono (Icc_subset_Icc_left (by linarith))).norm)
      fun x₂ hx₂ ↦ by linarith [havg₁ x₂ hx₂]).trans_eq <| by
        rw [show β - (β - L / 3) = L / 3 by ring]; field_simp [hL.ne']; ring
  have hcs : ∀ {u w : ℝ}, α ≤ u → u ≤ w → w ≤ β → w - u = L / 3 →
      ∫ s in u..w, ‖v s‖ ≤ Real.sqrt (L / 3) * Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2) :=
    fun {u w} hau huw hwβ hlen ↦ ((intervalIntegral_le_sqrt_mul_sqrt_sq huw
      ((hv_c.mono (Icc_subset_Icc hau hwβ)).norm)).trans_eq (by rw [hlen])).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| by
        rw [intervalIntegral.integral_of_le huw, intervalIntegral.integral_of_le hαβ.le]
        exact setIntegral_mono_set
          ((hv_c.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (ae_of_all _ fun _ ht ↦ ⟨hau.trans_lt ht.1, ht.2.trans hwβ⟩)) (Real.sqrt_nonneg _))
  have hcs1 := hcs le_rfl (by linarith) (by linarith) (by ring : α + L / 3 - α = L / 3)
  have hcs2 := hcs (by linarith) (by linarith) le_rfl (by ring : β - (β - L / 3) = L / 3)
  have hcoeff : (9 / L ^ 2) * Real.sqrt (L / 3) + (9 / L ^ 2) * Real.sqrt (L / 3) =
      6 * Real.sqrt 3 / (L * Real.sqrt L) := by
    rw [Real.sqrt_div hL.le]
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hL.ne', (Real.sqrt_pos.mpr hL).ne', hs3]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.mul_self_sqrt hL.le]
  have h9 : 0 ≤ 9 / L ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hcs1 h9, mul_le_mul_of_nonneg_left hcs2 h9,
    congrArg (· * Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2)) hcoeff]

/-- **Compact-cell pointwise solution supremum bound** on `[α, β] ⊆ [a, ∞)`. -/
theorem norm_fst_le_of_isComplexQuasiDerivPairOn_Icc {a α β : ℝ} {Q v v₁ : ℝ → ℂ}
    (hQ : LocallyIntegrableOn Q (Ici a) volume) (hv : IsComplexQuasiDerivPairOn 1 Q 0 a ⊤ v v₁)
    (haα : a ≤ α) (hαβ : α < β) {t : ℝ} (ht : t ∈ Icc α β) :
    ‖v t‖ ≤ ((1 + 6 * Real.sqrt 3) / Real.sqrt (β - α)) *
        Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2) +
      (β - α) * (∫ s in α..β, ‖Q s‖) * sSup ((fun s ↦ ‖v s‖) '' Icc α β) := by
  let L : ℝ := β - α; have hL : 0 < L := sub_pos.mpr hαβ
  let M_J : ℝ := ∫ s in α..β, ‖Q s‖; let V : ℝ := sSup ((fun s ↦ ‖v s‖) '' Icc α β)
  let D : ℝ := sSup ((fun s ↦ ‖v₁ s‖) '' Icc α β)
  have hsub_aβ : Icc α β ⊆ Ici a := fun _ hs ↦ haα.trans hs.1
  have hv_c : ContinuousOn v (Icc α β) := (sturmInterval_top a ▸ hv.continuousOn_fst).mono hsub_aβ
  have hv₁_c : ContinuousOn v₁ (Icc α β) :=
    (sturmInterval_top a ▸ hv.continuousOn_snd).mono hsub_aβ
  have hv₁_le : ∀ s ∈ Icc α β, ‖v₁ s‖ ≤ D := fun s hs ↦
    le_csSup (isCompact_Icc.image_of_continuousOn hv₁_c.norm).bddAbove ⟨s, hs, rfl⟩
  have hD0 : 0 ≤ D := (norm_nonneg (v₁ α)).trans (hv₁_le α (left_mem_Icc.mpr hαβ.le))
  have hD_bound : D ≤ (6 * Real.sqrt 3 / (L * Real.sqrt L)) *
      Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2) + M_J * V :=
    csSup_le ⟨‖v₁ α‖, α, left_mem_Icc.mpr hαβ.le, rfl⟩ <| by
      rintro _ ⟨s, hs, rfl⟩; exact norm_snd_le_of_isComplexQuasiDerivPairOn_Icc hQ hv haα hαβ hs
  have hint_le : ∀ {u w : ℝ}, u ∈ Icc α β → w ∈ Icc α β → ‖∫ s in u..w, v₁ s‖ ≤ L * D := by
    suffices h : ∀ {u w : ℝ}, u ∈ Icc α β → w ∈ Icc α β → u ≤ w → ‖∫ s in u..w, v₁ s‖ ≤ L * D by
      intro u w hu hw; rcases le_total u w with huw | hwu
      · exact h hu hw huw
      · rw [intervalIntegral.integral_symm, norm_neg]; exact h hw hu hwu
    intro u w hu hw huw
    have h2 : ∫ s in u..w, ‖v₁ s‖ ≤ ∫ _ in u..w, D := intervalIntegral.integral_mono_on huw
      ((hv₁_c.mono (Icc_subset_Icc hu.1 hw.2)).norm.intervalIntegrable_of_Icc (μ := volume) huw)
      intervalIntegrable_const fun s hs ↦ hv₁_le s ⟨hu.1.trans hs.1, hs.2.trans hw.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    exact (intervalIntegral.norm_integral_le_integral_norm huw).trans
      (h2.trans (mul_le_mul_of_nonneg_right (by linarith [hu.1, hw.2]) hD0))
  have havg : ‖v t‖ ≤ (1 / L) * (∫ y in α..β, ‖v y‖) + L * D :=
    (const_le_add_avg_mul ‖v t‖ (L * D) 1 hαβ hv_c.norm fun y hy ↦ by
      have hveq : v t = v y + ∫ s in y..t, v₁ s := by
        rw [← (sub_eq_intervalIntegral_of_pair hQ hv haα hαβ.le hy ht).1]; ring
      linarith [hveq ▸ norm_add_le (v y) (∫ s in y..t, v₁ s), hint_le hy ht]).trans_eq
      (by change L * D + (1 / L) * _ = _; ring)
  have hdiv_sqrt : (1 / L) * Real.sqrt L = 1 / Real.sqrt L := by
    nth_rw 1 [← Real.mul_self_sqrt hL.le]; field_simp [(Real.sqrt_pos.mpr hL).ne']
  calc ‖v t‖
    _ ≤ (1 / Real.sqrt L) * Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2) + L * ((6 * Real.sqrt 3 /
          (L * Real.sqrt L)) * Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2) + M_J * V) := by
        refine havg.trans ((add_le_add (mul_le_mul_of_nonneg_left
          (intervalIntegral_le_sqrt_mul_sqrt_sq hαβ.le hv_c.norm) (by positivity))
          (mul_le_mul_of_nonneg_left hD_bound hL.le)).trans_eq ?_)
        rw [← mul_assoc, hdiv_sqrt]
    _ = ((1 + 6 * Real.sqrt 3) / Real.sqrt L) * Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2) +
          L * M_J * V := by field_simp [hL.ne']; ring

/-- **Absorbed compact-cell bound for `‖v t‖`** when `(β - α) * ∫ s in α..β, ‖Q s‖ ≤ 1 / 2`. -/
theorem norm_fst_le_of_length_mul_integral_le_half {a α β : ℝ} {Q v v₁ : ℝ → ℂ}
    (hQ : LocallyIntegrableOn Q (Ici a) volume) (hv : IsComplexQuasiDerivPairOn 1 Q 0 a ⊤ v v₁)
    (haα : a ≤ α) (hαβ : α < β) (hhalf : (β - α) * (∫ s in α..β, ‖Q s‖) ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Icc α β) :
    ‖v t‖ ≤ (2 * (1 + 6 * Real.sqrt 3) / Real.sqrt (β - α)) *
      Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2) := by
  let V : ℝ := sSup ((fun s ↦ ‖v s‖) '' Icc α β)
  have hsub : Icc α β ⊆ Ici a := fun _ hs ↦ haα.trans hs.1
  have hV_bdd : BddAbove ((fun s ↦ ‖v s‖) '' Icc α β) := (isCompact_Icc.image_of_continuousOn
    ((sturmInterval_top a ▸ hv.continuousOn_fst).mono hsub).norm).bddAbove
  have hV0 : 0 ≤ V :=
    (norm_nonneg (v α)).trans (le_csSup hV_bdd ⟨α, left_mem_Icc.mpr hαβ.le, rfl⟩)
  have hV_le : V ≤ ((1 + 6 * Real.sqrt 3) / Real.sqrt (β - α)) *
      Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2) + (β - α) * (∫ s in α..β, ‖Q s‖) * V :=
    csSup_le ⟨‖v α‖, α, left_mem_Icc.mpr hαβ.le, rfl⟩ <| by
      rintro _ ⟨s, hs, rfl⟩; exact norm_fst_le_of_isComplexQuasiDerivPairOn_Icc hQ hv haα hαβ hs
  have h2 : V ≤ 2 * (((1 + 6 * Real.sqrt 3) / Real.sqrt (β - α)) *
      Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2)) := by linarith [mul_le_mul_of_nonneg_right hhalf hV0]
  exact (le_csSup hV_bdd ⟨t, ht, rfl⟩).trans (h2.trans_eq (by ring))

/-- **Absorbed compact-cell bound for `‖v₁ t‖`** when `(β - α) * ∫ s in α..β, ‖Q s‖ ≤ 1 / 2`. -/
theorem norm_snd_le_of_length_mul_integral_le_half {a α β : ℝ} {Q v v₁ : ℝ → ℂ}
    (hQ : LocallyIntegrableOn Q (Ici a) volume) (hv : IsComplexQuasiDerivPairOn 1 Q 0 a ⊤ v v₁)
    (haα : a ≤ α) (hαβ : α < β) (hhalf : (β - α) * (∫ s in α..β, ‖Q s‖) ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Icc α β) :
    ‖v₁ t‖ ≤ (6 * Real.sqrt 3 / ((β - α) * Real.sqrt (β - α)) +
        2 * (1 + 6 * Real.sqrt 3) * (∫ s in α..β, ‖Q s‖) / Real.sqrt (β - α)) *
      Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2) := by
  have hV_abs : sSup ((fun s ↦ ‖v s‖) '' Icc α β) ≤
      (2 * (1 + 6 * Real.sqrt 3) / Real.sqrt (β - α)) * Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2) :=
    csSup_le ⟨‖v α‖, α, left_mem_Icc.mpr hαβ.le, rfl⟩ <| by
      rintro _ ⟨s, hs, rfl⟩
      exact norm_fst_le_of_length_mul_integral_le_half hQ hv haα hαβ hhalf hs
  have hMJ : 0 ≤ ∫ s in α..β, ‖Q s‖ :=
    intervalIntegral.integral_nonneg hαβ.le fun _ _ ↦ norm_nonneg _
  have hsnd := norm_snd_le_of_isComplexQuasiDerivPairOn_Icc hQ hv haα hαβ ht
  linarith [(mul_le_mul_of_nonneg_left hV_abs hMJ).trans_eq (by ring :
    (∫ s in α..β, ‖Q s‖) * ((2 * (1 + 6 * Real.sqrt 3) / Real.sqrt (β - α)) *
      Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2)) =
    (2 * (1 + 6 * Real.sqrt 3) * (∫ s in α..β, ‖Q s‖) / Real.sqrt (β - α)) *
      Real.sqrt (∫ s in α..β, ‖v s‖ ^ 2))]

/-- Subdivision count `N(M) := ⌊2 (M + 1)⌋ + 1` so that `L = 1 / N(M)` gives `L * M ≤ 1 / 2`. -/
noncomputable def bstSubdivision (M : ℝ) : ℕ := Nat.floor (2 * (M + 1)) + 1

/-- Definitional unfolding of `ODE.bstSubdivision`. -/
theorem bstSubdivision_def (M : ℝ) : bstSubdivision M = Nat.floor (2 * (M + 1)) + 1 := by rfl

/-- At `M = 0`, `ODE.bstSubdivision 0 = 3`. -/
@[simp] theorem bstSubdivision_zero : bstSubdivision 0 = 3 := by
  have hfl : Nat.floor (2 * ((0 : ℝ) + 1)) = 2 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  rw [bstSubdivision_def, hfl]

/-- Explicit `H¹`-gradient energy interpolation constant `C₁(M)` depending only on `M`. -/
noncomputable def bstDerivConst (M : ℝ) : ℝ :=
  (6 * Real.sqrt 3 * (bstSubdivision M : ℝ) + 2 * (1 + 6 * Real.sqrt 3) * M) ^ 2

/-- Definitional unfolding of `ODE.bstDerivConst`. -/
theorem bstDerivConst_def (M : ℝ) : bstDerivConst M =
    (6 * Real.sqrt 3 * (bstSubdivision M : ℝ) + 2 * (1 + 6 * Real.sqrt 3) * M) ^ 2 := by rfl

/-- At `M = 0`, `ODE.bstDerivConst 0 = 972`. -/
@[simp] theorem bstDerivConst_zero : bstDerivConst 0 = 972 := by
  rw [bstDerivConst_def, bstSubdivision_zero]
  calc (6 * Real.sqrt 3 * (3 : ℝ) + 2 * (1 + 6 * Real.sqrt 3) * 0) ^ 2
    _ = 324 * Real.sqrt 3 ^ 2 := by ring
    _ = 972 := by rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- Positivity of `ODE.bstDerivConst M` for `0 ≤ M`. -/
theorem bstDerivConst_pos {M : ℝ} (hM : 0 ≤ M) : 0 < bstDerivConst M := by
  rw [bstDerivConst_def]
  have hN : (1 : ℝ) ≤ (bstSubdivision M : ℝ) := by
    rw [bstSubdivision_def]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hM2 : 0 ≤ 2 * (1 + 6 * Real.sqrt 3) * M := mul_nonneg (by positivity) hM
  exact sq_pos_of_pos (by positivity)

/-- Explicit potential-energy interpolation constant `C₂(M)` depending only on `M`. -/
noncomputable def bstPotentialConst (M : ℝ) : ℝ :=
  4 * (1 + 6 * Real.sqrt 3) ^ 2 * M * (bstSubdivision M : ℝ)

/-- Definitional unfolding of `ODE.bstPotentialConst`. -/
theorem bstPotentialConst_def (M : ℝ) : bstPotentialConst M =
    4 * (1 + 6 * Real.sqrt 3) ^ 2 * M * (bstSubdivision M : ℝ) := by rfl

/-- At `M = 0`, `ODE.bstPotentialConst 0 = 0`. -/
@[simp] theorem bstPotentialConst_zero : bstPotentialConst 0 = 0 := by
  rw [bstPotentialConst_def]; ring

/-- Nonnegativity of `ODE.bstPotentialConst M` for `0 ≤ M`. -/
theorem bstPotentialConst_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ bstPotentialConst M := by
  rw [bstPotentialConst_def]; positivity

/-- Positivity of `ODE.bstPotentialConst M` for `0 < M`. -/
theorem bstPotentialConst_pos {M : ℝ} (hM : 0 < M) : 0 < bstPotentialConst M := by
  rw [bstPotentialConst_def]
  have hN : (0 : ℝ) < (bstSubdivision M : ℝ) := by
    rw [bstSubdivision_def]; exact_mod_cast Nat.succ_pos _
  positivity

private lemma integrableOn_Ici_and_integral_le_of_Ico_grid {a L C : ℝ} {g h : ℝ → ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hg_nonneg : ∀ t ∈ Ici a, 0 ≤ g t)
    (hh_nonneg : ∀ t ∈ Ici a, 0 ≤ h t)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ici a)))
    (hh_int : IntegrableOn h (Ici a) volume)
    (hcell : ∀ m : ℕ,
      IntegrableOn g (Ico (a + (m : ℝ) * L) (a + ((m + 1 : ℕ) : ℝ) * L)) volume ∧
      ∫ t in Ico (a + (m : ℝ) * L) (a + ((m + 1 : ℕ) : ℝ) * L), g t ≤
        C * ∫ t in Ico (a + (m : ℝ) * L) (a + ((m + 1 : ℕ) : ℝ) * L), h t) :
    IntegrableOn g (Ici a) volume ∧ ∫ t in Ici a, g t ≤ C * ∫ t in Ici a, h t := by
  let K : ℕ → Set ℝ := fun m ↦ Ico (a + (m : ℝ) * L) (a + ((m + 1 : ℕ) : ℝ) * L)
  have hK_sub : ∀ m : ℕ, K m ⊆ Ici a := fun m t ht ↦
    ht.1.trans' (by linarith [mul_nonneg (Nat.cast_nonneg m) hL.le])
  have hK_disj : Pairwise (Disjoint on K) := by
    suffices hlt : ∀ {u v : ℕ}, u < v → Disjoint (K u) (K v) from fun i j hij ↦
      hij.lt_or_gt.elim hlt (fun h ↦ (hlt h).symm)
    intro u v huv; refine disjoint_left.mpr fun t htu htv ↦ ?_
    linarith [htu.2, htv.1, mul_le_mul_of_nonneg_right (by exact_mod_cast huv :
      ((u + 1 : ℕ) : ℝ) ≤ (v : ℝ)) hL.le]
  have hK_union : (⋃ m : ℕ, K m) = Ici a := by
    refine Subset.antisymm (iUnion_subset hK_sub) fun t ht ↦
      mem_iUnion.mpr ⟨Nat.floor ((t - a) / L), ?_, ?_⟩
    · linarith [(le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hL.le))]
    · push_cast; linarith [(div_lt_iff₀ hL).mp (Nat.lt_floor_add_one ((t - a) / L))]
  have hlint_set : ∀ {s : Set ℝ} {φ : ℝ → ℝ}, MeasurableSet s → (∀ t ∈ s, 0 ≤ φ t) →
      IntegrableOn φ s volume → ∫⁻ t in s, ‖φ t‖ₑ ∂volume = ENNReal.ofReal (∫ t in s, φ t) :=
    fun hm h0 hint ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
      exact congrArg ENNReal.ofReal (setIntegral_congr_fun hm fun t ht ↦
        Real.norm_of_nonneg (h0 t ht))
  have h_le_enn : ∫⁻ t in Ici a, ‖g t‖ₑ ∂volume ≤ ENNReal.ofReal (C * ∫ t in Ici a, h t) := by
    calc ∫⁻ t in Ici a, ‖g t‖ₑ ∂volume
      _ = ∑' m : ℕ, ENNReal.ofReal (∫ t in K m, g t) := by
          rw [← hK_union, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hK_disj]
          exact tsum_congr fun m ↦
            hlint_set measurableSet_Ico (fun t ht ↦ hg_nonneg t (hK_sub m ht)) (hcell m).1
      _ ≤ ENNReal.ofReal C * ∑' m : ℕ, ∫⁻ t in K m, ‖h t‖ₑ ∂volume := by
          refine (tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal (hcell m).2).trans_eq ?_
          rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun m ↦ ?_
          rw [ENNReal.ofReal_mul hC, hlint_set measurableSet_Ico
            (fun t ht ↦ hh_nonneg t (hK_sub m ht)) (hh_int.mono_set (hK_sub m))]
      _ = ENNReal.ofReal (C * ∫ t in Ici a, h t) := by
          rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ico) hK_disj, hK_union,
            hlint_set measurableSet_Ici hh_nonneg hh_int, ENNReal.ofReal_mul hC]
  have hg_int : IntegrableOn g (Ici a) volume :=
    ⟨hg_meas, hasFiniteIntegral_iff_eNorm.mpr (h_le_enn.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hg_int, ?_⟩; rw [hlint_set measurableSet_Ici hg_nonneg hg_int] at h_le_enn
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC (setIntegral_nonneg measurableSet_Ici hh_nonneg))).mp h_le_enn

private lemma bst_subcell_bounds {a M : ℝ} {Q : ℝ → ℂ}
    (hQ : LocallyIntegrableOn Q (Ici a) volume)
    (hM : ∀ n : ℕ, ∫ t in a + (n : ℝ)..a + (n : ℝ) + 1, ‖Q t‖ ≤ M) (m : ℕ) :
    let N : ℕ := bstSubdivision M; let L : ℝ := 1 / (N : ℝ)
    let α := a + (m : ℝ) * L; let β := a + ((m + 1 : ℕ) : ℝ) * L
    a ≤ α ∧ α < β ∧ β - α = L ∧ ∫ s in α..β, ‖Q s‖ ≤ M ∧
      (β - α) * (∫ s in α..β, ‖Q s‖) ≤ 1 / 2 := by
  intro N L α β; let q : ℕ := m / N
  have hN_pos : 1 ≤ N := by dsimp only [N]; rw [bstSubdivision_def]; omega
  have hN_cast : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL : 0 < L := one_div_pos.mpr hN_cast
  have h2M : 2 * (M + 1) < (N : ℝ) := by
    dsimp only [N]; rw [bstSubdivision_def]; push_cast; exact Nat.lt_floor_add_one _
  have hLM : L * M ≤ 1 / 2 := by
    calc L * M = M / (N : ℝ) := by simp [L, div_eq_inv_mul, mul_comm]
      _ ≤ ((N : ℝ) / 2) / (N : ℝ) := div_le_div_of_nonneg_right (by linarith) hN_cast.le
      _ = 1 / 2 := by field_simp [hN_cast.ne']
  have haα : a ≤ α := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hL.le]
  have hαβ : α < β := by
    dsimp only [α, β]
    linarith [mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self m :
      (m : ℝ) < ((m + 1 : ℕ) : ℝ)) hL]
  have hlen : β - α = L := by dsimp only [α, β]; push_cast; ring
  have hα_ge : a + (q : ℝ) ≤ α := by
    have hm_ge : (q : ℝ) * (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_mul_le_self m N
    have hqN : (q : ℝ) * (N : ℝ) * L = (q : ℝ) := by simp [L, hN_cast.ne']
    dsimp only [α]; linarith [mul_le_mul_of_nonneg_right hm_ge hL.le]
  have hβ_le : β ≤ a + (q : ℝ) + 1 := by
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (N : ℝ) := by
      have hdiv := Nat.div_add_mod m N; have hmod := Nat.mod_lt m hN_pos
      have h1 : m + 1 ≤ N * q + N := by dsimp only [q]; omega
      exact_mod_cast (h1.trans_eq (by ring : N * q + N = (q + 1) * N))
    have hqN : ((q + 1 : ℕ) : ℝ) * (N : ℝ) * L = (q : ℝ) + 1 := by
      push_cast; simp only [L]; field_simp [hN_cast.ne']
    dsimp only [β]; linarith [mul_le_mul_of_nonneg_right hm_le hL.le]
  have hint_q : IntegrableOn (fun s ↦ ‖Q s‖) (Ioc (a + (q : ℝ)) (a + (q : ℝ) + 1)) volume :=
    ((integrableOn_Icc_Ici hQ (by linarith [Nat.cast_nonneg (α := ℝ) q])).mono_set
      Ioc_subset_Icc_self).norm
  have hMJ : ∫ s in α..β, ‖Q s‖ ≤ M := by
    rw [intervalIntegral.integral_of_le hαβ.le]
    have hsub := setIntegral_norm_mono hint_q (Ioc_subset_Ioc hα_ge hβ_le)
    rw [← intervalIntegral.integral_of_le (by linarith : a + (q : ℝ) ≤ a + (q : ℝ) + 1)] at hsub
    exact hsub.trans (hM q)
  exact ⟨haα, hαβ, hlen, hMJ, hlen ▸ (mul_le_mul_of_nonneg_left hMJ hL.le).trans hLM⟩

/-- **Behrndt–Schmitz–Trunk $H^1$ and potential-energy interpolation theorem** on `[a, ∞)`. -/
theorem behrndt_schmitz_trunk_energy_interpolation {a M : ℝ} {Q v v₁ : ℝ → ℂ}
    (hQ_loc : LocallyIntegrableOn Q (Ici a) volume) (hM0 : 0 ≤ M)
    (hM : ∀ n : ℕ, ∫ t in a + (n : ℝ)..a + (n : ℝ) + 1, ‖Q t‖ ≤ M)
    (hv : IsComplexQuasiDerivPairOn 1 Q 0 a ⊤ v v₁)
    (hv_L2 : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Ici a) volume) :
    IntegrableOn (fun t ↦ ‖v₁ t‖ ^ 2) (Ici a) volume ∧
      IntegrableOn (fun t ↦ ‖deriv v t‖ ^ 2) (Ici a) volume ∧
      IntegrableOn (fun t ↦ ‖Q t‖ * ‖v t‖ ^ 2) (Ici a) volume ∧
      (∫ t in Ici a, ‖v₁ t‖ ^ 2 ≤ bstDerivConst M * ∫ t in Ici a, ‖v t‖ ^ 2) ∧
      (∫ t in Ici a, ‖deriv v t‖ ^ 2 ≤ bstDerivConst M * ∫ t in Ici a, ‖v t‖ ^ 2) ∧
      (∫ t in Ici a, ‖Q t‖ * ‖v t‖ ^ 2 ≤ bstPotentialConst M * ∫ t in Ici a, ‖v t‖ ^ 2) := by
  let N : ℕ := bstSubdivision M; let L : ℝ := 1 / (N : ℝ)
  have hL : 0 < L := one_div_pos.mpr (by dsimp only [N]; rw [bstSubdivision_def]; positivity)
  have hv_c : ContinuousOn v (Ici a) := sturmInterval_top a ▸ hv.continuousOn_fst
  have hv₁_c : ContinuousOn v₁ (Ici a) := sturmInterval_top a ▸ hv.continuousOn_snd
  have hico_eq : ∀ {α β : ℝ} (hαβ : α ≤ β) (f : ℝ → ℝ), ∫ t in Ico α β, f t = ∫ t in α..β, f t :=
    fun hαβ f ↦ by rw [intervalIntegral.integral_of_le hαβ,
      Measure.restrict_congr_set (Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm)]
  have hsq_le : ∀ {x A E : ℝ}, 0 ≤ x → 0 ≤ A → 0 ≤ E →
      x ≤ A * Real.sqrt E → x ^ 2 ≤ A ^ 2 * E := fun {x A E} hx hA hE hle ↦ by
    refine (sq_le_sq' (by nlinarith [Real.sqrt_nonneg E]) hle).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hE]
  have hcell_v₁ : ∀ m : ℕ, IntegrableOn (fun t ↦ ‖v₁ t‖ ^ 2)
      (Ico (a + (m : ℝ) * L) (a + ((m + 1 : ℕ) : ℝ) * L)) volume ∧
      ∫ t in Ico (a + (m : ℝ) * L) (a + ((m + 1 : ℕ) : ℝ) * L), ‖v₁ t‖ ^ 2 ≤ bstDerivConst M *
        ∫ t in Ico (a + (m : ℝ) * L) (a + ((m + 1 : ℕ) : ℝ) * L), ‖v t‖ ^ 2 := fun m ↦ by
    obtain ⟨haα, hαβ, hlen, _, hhalf⟩ := bst_subcell_bounds hQ_loc hM m
    let α := a + (m : ℝ) * L; let β := a + ((m + 1 : ℕ) : ℝ) * L
    have hsub_a : Icc α β ⊆ Ici a := fun _ hs ↦ haα.trans hs.1
    refine ⟨((hv₁_c.mono hsub_a).norm.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self, ?_⟩
    let A : ℝ := 6 * Real.sqrt 3 / (L * Real.sqrt L) + 2 * (1 + 6 * Real.sqrt 3) * M / Real.sqrt L
    have hE0 : 0 ≤ ∫ s in α..β, ‖v s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hαβ.le fun _ _ ↦ sq_nonneg _
    have hpt : ∀ t ∈ Icc α β, ‖v₁ t‖ ^ 2 ≤ A ^ 2 * ∫ s in α..β, ‖v s‖ ^ 2 := fun t ht ↦ by
      have h1 := norm_snd_le_of_length_mul_integral_le_half hQ_loc hv haα hαβ hhalf ht
      rw [hlen] at h1
      have h2 : 6 * Real.sqrt 3 / (L * Real.sqrt L) +
          2 * (1 + 6 * Real.sqrt 3) * (∫ s in α..β, ‖Q s‖) / Real.sqrt L ≤ A := by
        dsimp only [A]; gcongr
      exact hsq_le (norm_nonneg _) (by positivity) hE0
        (h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)))
    change ∫ t in Ico α β, ‖v₁ t‖ ^ 2 ≤ bstDerivConst M * ∫ t in Ico α β, ‖v t‖ ^ 2
    rw [hico_eq hαβ.le, hico_eq hαβ.le]
    have hint_le := intervalIntegral.integral_mono_on hαβ.le
      (((hv₁_c.mono hsub_a).norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hαβ.le)
      intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hint_le
    have hLA : L * A ^ 2 = bstDerivConst M := by
      rw [bstDerivConst_def, show (bstSubdivision M : ℝ) = 1 / L by simp [L, N]]
      dsimp only [A]; field_simp [hL.ne', (Real.sqrt_pos.mpr hL).ne']
      exact (Real.sq_sqrt hL.le).symm
    exact hint_le.trans_eq (by rw [← mul_assoc, hLA])
  have hcell_Qv : ∀ m : ℕ, IntegrableOn (fun t ↦ ‖Q t‖ * ‖v t‖ ^ 2)
      (Ico (a + (m : ℝ) * L) (a + ((m + 1 : ℕ) : ℝ) * L)) volume ∧
      ∫ t in Ico (a + (m : ℝ) * L) (a + ((m + 1 : ℕ) : ℝ) * L), ‖Q t‖ * ‖v t‖ ^ 2 ≤
        bstPotentialConst M *
          ∫ t in Ico (a + (m : ℝ) * L) (a + ((m + 1 : ℕ) : ℝ) * L), ‖v t‖ ^ 2 := fun m ↦ by
    obtain ⟨haα, hαβ, hlen, hMJ, hhalf⟩ := bst_subcell_bounds hQ_loc hM m
    let α := a + (m : ℝ) * L; let β := a + ((m + 1 : ℕ) : ℝ) * L
    have hsub_a : Icc α β ⊆ Ici a := fun _ hs ↦ haα.trans hs.1
    have hQ_icc : IntegrableOn (fun s ↦ ‖Q s‖) (Icc α β) volume :=
      (integrableOn_Icc_Ici hQ_loc haα).norm
    have hQv_icc : IntegrableOn (fun t ↦ ‖Q t‖ * ‖v t‖ ^ 2) (Icc α β) volume :=
      hQ_icc.mul_continuousOn ((hv_c.mono hsub_a).norm.pow 2) isCompact_Icc
    refine ⟨hQv_icc.mono_set Ico_subset_Icc_self, ?_⟩
    let B : ℝ := 2 * (1 + 6 * Real.sqrt 3) / Real.sqrt L
    have hE0 : 0 ≤ ∫ s in α..β, ‖v s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hαβ.le fun _ _ ↦ sq_nonneg _
    have hpt : ∀ t ∈ Icc α β, ‖Q t‖ * ‖v t‖ ^ 2 ≤ ‖Q t‖ * (B ^ 2 * ∫ s in α..β, ‖v s‖ ^ 2) :=
      fun t ht ↦ by
        have h1 := norm_fst_le_of_length_mul_integral_le_half hQ_loc hv haα hαβ hhalf ht
        rw [hlen] at h1
        exact mul_le_mul_of_nonneg_left (hsq_le (norm_nonneg _) (by positivity) hE0 h1)
          (norm_nonneg _)
    change ∫ t in Ico α β, ‖Q t‖ * ‖v t‖ ^ 2 ≤ bstPotentialConst M * ∫ t in Ico α β, ‖v t‖ ^ 2
    rw [hico_eq hαβ.le, hico_eq hαβ.le]
    have hint_le := intervalIntegral.integral_mono_on hαβ.le
      (IntegrableOn.intervalIntegrable (by rw [uIcc_of_le hαβ.le]; exact hQv_icc))
      ((IntegrableOn.intervalIntegrable (by rw [uIcc_of_le hαβ.le]; exact hQ_icc)).mul_const _)
      hpt
    rw [intervalIntegral.integral_mul_const] at hint_le
    have hC2 : M * B ^ 2 = bstPotentialConst M := by
      rw [bstPotentialConst_def, show (bstSubdivision M : ℝ) = 1 / L by simp [L, N]]
      dsimp only [B]; rw [div_pow, Real.sq_sqrt hL.le]; ring
    exact (hint_le.trans (mul_le_mul_of_nonneg_right hMJ
      (mul_nonneg (sq_nonneg _) hE0))).trans_eq (by rw [← mul_assoc, hC2])
  obtain ⟨hv₁_int, hv₁_le⟩ := integrableOn_Ici_and_integral_le_of_Ico_grid hL
    (bstDerivConst_pos hM0).le (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ sq_nonneg _)
    ((hv₁_c.norm.pow 2).aestronglyMeasurable measurableSet_Ici) hv_L2 hcell_v₁
  obtain ⟨hQv_int, hQv_le⟩ := integrableOn_Ici_and_integral_le_of_Ico_grid hL
    (bstPotentialConst_nonneg hM0) (fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (fun _ _ ↦ sq_nonneg _) (hQ_loc.aestronglyMeasurable.norm.mul
      ((hv_c.norm.pow 2).aestronglyMeasurable measurableSet_Ici)) hv_L2 hcell_Qv
  have hae_deriv : (fun t ↦ ‖deriv v t‖ ^ 2) =ᵐ[volume.restrict (Ici a)] fun t ↦ ‖v₁ t‖ ^ 2 := by
    filter_upwards [show ∀ᵐ t ∂volume.restrict (Ici a), deriv v t = v₁ t by
      simpa only [sturmInterval_top, Pi.one_apply, div_one] using hv.ae_deriv_fst] with t ht
    rw [ht]
  exact ⟨hv₁_int, hv₁_int.congr_fun_ae hae_deriv.symm, hQv_int, hv₁_le,
    (integral_congr_ae hae_deriv).symm ▸ hv₁_le, hQv_le⟩

/-- **Qualitative `MemUlocLp` form of the Behrndt–Schmitz–Trunk energy interpolation theorem**. -/
theorem behrndt_schmitz_trunk_energy_interpolation_of_memUlocLp {a R : ℝ} (hR : 0 < R)
    {Q v v₁ : ℝ → ℂ} (hQ_loc : LocallyIntegrableOn Q (Ici a) volume)
    (hQ_uloc : PaperLib.MeasureTheory.MemUlocLp volume R 1 ((Ici a).indicator Q))
    (hv : IsComplexQuasiDerivPairOn 1 Q 0 a ⊤ v v₁)
    (hv_L2 : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Ici a) volume) :
    IntegrableOn (fun t ↦ ‖v₁ t‖ ^ 2) (Ici a) volume ∧
      IntegrableOn (fun t ↦ ‖deriv v t‖ ^ 2) (Ici a) volume ∧
      IntegrableOn (fun t ↦ ‖Q t‖ * ‖v t‖ ^ 2) (Ici a) volume ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧
        (∫ t in Ici a, ‖v₁ t‖ ^ 2 ≤ C₁ * ∫ t in Ici a, ‖v t‖ ^ 2) ∧
        (∫ t in Ici a, ‖deriv v t‖ ^ 2 ≤ C₁ * ∫ t in Ici a, ‖v t‖ ^ 2) ∧
        (∫ t in Ici a, ‖Q t‖ * ‖v t‖ ^ 2 ≤ C₂ * ∫ t in Ici a, ‖v t‖ ^ 2) := by
  obtain ⟨M, hM0, hM⟩ :=
    (memUlocLp_indicator_Ici_iff_forall_intervalIntegral_le_of_pos hR hQ_loc).mp hQ_uloc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    behrndt_schmitz_trunk_energy_interpolation hQ_loc hM0 hM hv hv_L2
  exact ⟨h1, h2, h3, bstDerivConst M, bstPotentialConst M,
    bstDerivConst_pos hM0, bstPotentialConst_nonneg hM0, h4, h5, h6⟩

end BehrndtSchmitzTrunk

section Witnesses
/-- Positive `L^1_uloc` witness: `Q₀ ≡ 1` on `[0, ∞)` belongs to `MemUlocLp volume 1 1`. -/
theorem memUlocLp_indicator_Ici_one :
    PaperLib.MeasureTheory.MemUlocLp volume 1 1 ((Ici (0 : ℝ)).indicator (1 : ℝ → ℂ)) :=
  (memUlocLp_indicator_Ici_iff_forall_intervalIntegral_le
    (locallyIntegrableOn_const (1 : ℂ))).mpr ⟨1, zero_le_one, fun _ ↦ by simp⟩

/-- Positive energy-interpolation witness: `v(x) = Complex.exp (-x)` solves `v'' = v` on `[0, ∞)`
with `L^1_uloc` potential `Q₀ ≡ 1` and exact energies `1 / 2`. -/
theorem energyInterpolation_exp_neg_witness :
    IsComplexQuasiDerivPairOn 1 1 0 0 ⊤
        (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) (fun x : ℝ ↦ -Complex.exp (-(x : ℂ))) ∧
      PaperLib.MeasureTheory.MemUlocLp volume 1 1 ((Ici (0 : ℝ)).indicator (1 : ℝ → ℂ)) ∧
      IntegrableOn (fun t : ℝ ↦ ‖Complex.exp (-(t : ℂ))‖ ^ 2) (Ici 0) volume ∧
      IntegrableOn (fun t : ℝ ↦ ‖-Complex.exp (-(t : ℂ))‖ ^ 2) (Ici 0) volume ∧
      IntegrableOn (fun t : ℝ ↦ ‖deriv (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) t‖ ^ 2)
        (Ici 0) volume ∧
      IntegrableOn (fun t : ℝ ↦ ‖(1 : ℂ)‖ * ‖Complex.exp (-(t : ℂ))‖ ^ 2) (Ici 0) volume ∧
      (∫ t in Ici (0 : ℝ), ‖Complex.exp (-(t : ℂ))‖ ^ 2 = 1 / 2) ∧
      (∫ t in Ici (0 : ℝ), ‖-Complex.exp (-(t : ℂ))‖ ^ 2 = 1 / 2) ∧
      (∫ t in Ici (0 : ℝ), ‖deriv (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) t‖ ^ 2 = 1 / 2) ∧
      (∫ t in Ici (0 : ℝ), ‖(1 : ℂ)‖ * ‖Complex.exp (-(t : ℂ))‖ ^ 2 = 1 / 2) := by
  let g : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-2 * t)
  have hg_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp (-2 * t)) t := fun t _ ↦
    (((Real.hasDerivAt_exp (-2 * t)).comp t
      ((hasDerivAt_id t).const_mul (-2 : ℝ))).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)).const_mul
      (-(1 / 2 : ℝ))
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t)) (Ici 0) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact integrableOn_Ioi_deriv_of_nonneg' hg_deriv (fun t _ ↦ (Real.exp_pos _).le) hg_tend
  have hval_exp : ∫ t in Ici (0 : ℝ), Real.exp (-2 * t) = 1 / 2 := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
      integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv (fun t _ ↦ (Real.exp_pos _).le) hg_tend]
    simp [g]
  have hnorm_eq : (fun t : ℝ ↦ ‖Complex.exp (-(t : ℂ))‖ ^ 2) = fun t : ℝ ↦ Real.exp (-2 * t) := by
    ext t; rw [show ‖Complex.exp (-(t : ℂ))‖ = Real.exp (-t) by simp [← Complex.ofReal_neg],
      ← Real.exp_nat_mul]; congr 1; ring
  have hnorm_deriv : (fun t : ℝ ↦ ‖deriv (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) t‖ ^ 2) =
      fun t : ℝ ↦ Real.exp (-2 * t) := by
    ext t; rw [HasDerivAt.deriv (by simpa only [Function.comp_def, mul_neg_one] using
      ((Complex.hasDerivAt_exp (-(t : ℂ))).comp (t : ℂ) (hasDerivAt_neg (t : ℂ))).comp_ofReal),
      norm_neg]; exact congrFun hnorm_eq t
  exact ⟨isComplexQuasiDerivPairOn_exp_neg, memUlocLp_indicator_Ici_one,
    by simpa only [hnorm_eq] using hint_exp, by simpa only [norm_neg, hnorm_eq] using hint_exp,
    by simpa only [hnorm_deriv] using hint_exp,
    by simpa only [norm_one, one_mul, hnorm_eq] using hint_exp,
    by simpa only [hnorm_eq] using hval_exp, by simpa only [norm_neg, hnorm_eq] using hval_exp,
    by simpa only [hnorm_deriv] using hval_exp,
    by simpa only [norm_one, one_mul, hnorm_eq] using hval_exp⟩

/-- The linear potential `Q₁(x) = x + 1` is locally integrable on `[0, ∞)`. -/
theorem locallyIntegrableOn_linear_Ici_zero :
    LocallyIntegrableOn (fun x : ℝ ↦ (x + 1 : ℂ)) (Ici 0) volume :=
  (Complex.continuous_ofReal.add continuous_const).locallyIntegrable.locallyIntegrableOn _

/-- Exact unit-cell integral `∫_n^{n+1} |t + 1| dt = n + 3 / 2` for `Q₁(x) = x + 1`. -/
theorem intervalIntegral_norm_linear_unit_cell (n : ℕ) :
    ∫ t in (0 : ℝ) + (n : ℝ)..(0 : ℝ) + (n : ℝ) + 1, ‖(t + 1 : ℂ)‖ = (n : ℝ) + 3 / 2 := by
  have hcongr : EqOn (fun t : ℝ ↦ ‖(t + 1 : ℂ)‖) (fun t : ℝ ↦ t + 1)
      (uIcc ((0 : ℝ) + (n : ℝ)) ((0 : ℝ) + (n : ℝ) + 1)) := fun t ht ↦ by
    rw [uIcc_of_le (by linarith)] at ht
    have ht0 : 0 ≤ t + 1 := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
    simp [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg ht0]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ by simpa using (((hasDerivAt_id t).add_const 1).pow 2).div_const 2)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring

/-- Negative `L^1_uloc` witness: `Q₁(x) = x + 1` is in `L^1_loc([0, ∞))` yet not `MemUlocLp`. -/
theorem not_memUlocLp_indicator_Ici_linear :
    ¬ PaperLib.MeasureTheory.MemUlocLp volume 1 1
        ((Ici (0 : ℝ)).indicator fun x : ℝ ↦ (x + 1 : ℂ)) := by
  intro hmem
  obtain ⟨M, _, hM⟩ := (memUlocLp_indicator_Ici_iff_forall_intervalIntegral_le
    locallyIntegrableOn_linear_Ici_zero).mp hmem
  let n : ℕ := Nat.floor (max M 0) + 1
  have h1 := hM n; rw [intervalIntegral_norm_linear_unit_cell n] at h1
  have hn : max M 0 < (n : ℝ) := by dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _
  linarith [le_max_left M 0]
end Witnesses
end ODE
end
