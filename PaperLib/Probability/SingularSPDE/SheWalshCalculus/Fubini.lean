/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Calculus

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Stochastic Fubini Theorem for the Whole-Line Walsh Integral

Bochner-integral predictability closure and stochastic Fubini theorems for any whole-line Walsh
martingale-measure stochastic integral `IsLineWalshIntegralFor μ ℱ T W J` in
`ProbabilityTheory.SheCore`.

## Main declarations

* Predictable Bochner closure: `IsLinePredictableWalshIntegrand.bochner_integral`.
* `L²`-valued and pointwise stochastic Fubini theorems:
  `IsLineWalshIntegralFor.stochastic_fubini_lp_of_integrable`,
  `IsLineWalshIntegralFor.stochastic_fubini_lp`,
  `IsLineWalshIntegralFor.stochastic_fubini_sigmaFinite`,
  `IsLineWalshIntegralFor.stochastic_fubini_finiteMeasure_of_integrable`,
  `IsLineWalshIntegralFor.stochastic_fubini_finiteMeasure`,
  `IsLineWalshIntegralFor.stochastic_fubini_countable`.
* Signed-density and compactly supported corollaries:
  `IsLineWalshIntegralFor.stochastic_fubini_signedDensity`,
  `IsLineWalshIntegralFor.stochastic_fubini_compactSupport`.
* Witnesses (under standard Lean axioms):
  `IsLineWalshIntegralFor.stochastic_fubini_const`,
  `IsLineWalshIntegralFor.stochastic_fubini_twoPoint`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory.SheCore

section PrivateLpBochnerHelpers

private lemma toLp_eq_of_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hfg : f =ᵐ[ν] g) :
    hf.toLp f = hg.toLp g :=
  Lp.ext (hf.coeFn_toLp.trans (hfg.trans hg.coeFn_toLp.symm))

private lemma norm_sq_toLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ by simp [hx, sq])

private lemma norm_toLp_eq_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ = Real.sqrt (∫ x, (f x) ^ 2 ∂ν) := by
  rw [← norm_sq_toLp hf, Real.sqrt_sq (norm_nonneg _)]

private lemma tendsto_toLp_of_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {Hn : ℕ → α → ℝ} {H : α → ℝ} (hHn : ∀ n, MemLp (Hn n) 2 ν) (hH : MemLp H 2 ν)
    (htend : Tendsto (fun n ↦ ∫ a, (Hn n a - H a) ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hHn n).toLp (Hn n)) atTop (𝓝 (hH.toLp H)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ n, ‖(hHn n).toLp (Hn n) - hH.toLp H‖ ^ 2 = ∫ a, (Hn n a - H a) ^ 2 ∂ν :=
    fun n ↦ by
      have hsub : MemLp (fun a ↦ Hn n a - H a) 2 ν := (hHn n).sub hH
      have heq : (hHn n).toLp (Hn n) - hH.toLp H = hsub.toLp (fun a ↦ Hn n a - H a) :=
        Lp.ext <| by
          filter_upwards [Lp.coeFn_sub ((hHn n).toLp _) (hH.toLp _), (hHn n).coeFn_toLp,
            hH.coeFn_toLp, hsub.coeFn_toLp] with a hs h1 h2 h3
          rw [hs, Pi.sub_apply, h1, h2, ← h3]
      rw [heq, norm_sq_toLp hsub]
  simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp htend).congr fun n ↦ by
    dsimp only [Function.comp_apply]; rw [← hnorm n, Real.sqrt_sq (norm_nonneg _)]

private noncomputable def clampNat (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private lemma abs_clampNat_le (n : ℕ) (x : ℝ) : |clampNat n x| ≤ |x| := by
  dsimp only [clampNat]; rcases le_total x (n : ℝ) with h1 | h1
  · rw [min_eq_right h1]; rcases le_total (-(n : ℝ)) x with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
        abs_of_nonpos (h2.trans (by linarith))]; linarith
  · rw [min_eq_left h1, max_eq_right (by linarith : -(n : ℝ) ≤ (n : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by linarith)]; exact h1

private lemma abs_clampNat_le_nat (n : ℕ) (x : ℝ) : |clampNat n x| ≤ (n : ℝ) :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampNat_eventually_eq (x : ℝ) : ∃ N : ℕ, ∀ n ≥ N, clampNat n x = x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|; refine ⟨N, fun n hn ↦ ?_⟩
  have hle : |x| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
  rw [abs_le] at hle; simp [clampNat, min_eq_right hle.2, max_eq_right hle.1]

private lemma dense_span_rect_indicator_Lp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (ν₀ : Measure β) [SigmaFinite ν] [SigmaFinite ν₀] :
    (Submodule.span ℝ {u : Lp ℝ 2 (ν.prod ν₀) |
      ∃ (A : Set α) (B : Set β) (hA : MeasurableSet A) (hB : MeasurableSet B)
        (hνA : ν A < ∞) (hν₀B : ν₀ B < ∞),
        u = indicatorConstLp 2 (hA.prod hB)
          (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hνA hν₀B).ne)
          (1 : ℝ)}).topologicalClosure = ⊤ := by
  let G : Set (Lp ℝ 2 (ν.prod ν₀)) := {u |
    ∃ (A : Set α) (B : Set β) (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hνA : ν A < ∞) (hν₀B : ν₀ B < ∞),
      u = indicatorConstLp 2 (hA.prod hB)
        (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hνA hν₀B).ne) (1 : ℝ)}
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  have horth : (Submodule.span ℝ G)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv_inner : ∀ (A : Set α) (B : Set β) (hA : MeasurableSet A) (hB : MeasurableSet B)
        (hνA : ν A < ∞) (hν₀B : ν₀ B < ∞),
        ∫ p in A ×ˢ B, (v : α × β → ℝ) p ∂(ν.prod ν₀) = 0 := by
      intro A B hA hB hνA hν₀B
      have hfin : (ν.prod ν₀) (A ×ˢ B) ≠ ∞ := by
        rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hνA hν₀B).ne
      have hg : indicatorConstLp 2 (hA.prod hB) hfin (1 : ℝ) ∈ Submodule.span ℝ G :=
        Submodule.subset_span ⟨A, B, hA, hB, hνA, hν₀B, rfl⟩
      have h0 := (Submodule.mem_orthogonal' (Submodule.span ℝ G) v).mp hv _ hg
      rwa [real_inner_comm, L2.inner_indicatorConstLp_one (hA.prod hB) hfin v] at h0
    let C : Set (Set α) := {A | MeasurableSet A ∧ ν A < ∞}
    let D : Set (Set β) := {B | MeasurableSet B ∧ ν₀ B < ∞}
    let S : Set (Set (α × β)) := Set.image2 (· ×ˢ ·) C D
    have hC_gen : MeasurableSpace.generateFrom C = ‹MeasurableSpace α› := by
      refine le_antisymm (MeasurableSpace.generateFrom_le fun _ h ↦ h.1) ?_
      intro s hs
      rw [show s = ⋃ n, s ∩ spanningSets ν n from by
        ext x; simp only [mem_iUnion, mem_inter_iff]; exact ⟨fun hx ↦ by
          obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ x)
          exact ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩]
      exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨hs.inter (measurableSet_spanningSets ν n),
          (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)⟩
    have hD_gen : MeasurableSpace.generateFrom D = ‹MeasurableSpace β› := by
      refine le_antisymm (MeasurableSpace.generateFrom_le fun _ h ↦ h.1) ?_
      intro t ht
      rw [show t = ⋃ n, t ∩ spanningSets ν₀ n from by
        ext y; simp only [mem_iUnion, mem_inter_iff]; exact ⟨fun hy ↦ by
          obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_spanningSets ν₀ ▸ mem_univ y)
          exact ⟨n, hy, hn⟩, fun ⟨_, hy, _⟩ ↦ hy⟩]
      exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨ht.inter (measurableSet_spanningSets ν₀ n),
          (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν₀ n)⟩
    have hC_cov : IsCountablySpanning C :=
      ⟨spanningSets ν, fun n ↦ ⟨measurableSet_spanningSets ν n, measure_spanningSets_lt_top ν n⟩,
        iUnion_spanningSets ν⟩
    have hD_cov : IsCountablySpanning D :=
      ⟨spanningSets ν₀, fun n ↦ ⟨measurableSet_spanningSets ν₀ n, measure_spanningSets_lt_top ν₀ n⟩,
        iUnion_spanningSets ν₀⟩
    have hgen : MeasurableSpace.generateFrom S = Prod.instMeasurableSpace :=
      generateFrom_eq_prod hC_gen hD_gen hC_cov hD_cov
    have hpiC : IsPiSystem C := fun _ h1 _ h2 _ ↦
      ⟨h1.1.inter h2.1, (measure_mono inter_subset_left).trans_lt h1.2⟩
    have hpiD : IsPiSystem D := fun _ h1 _ h2 _ ↦
      ⟨h1.1.inter h2.1, (measure_mono inter_subset_left).trans_lt h1.2⟩
    have hpi : IsPiSystem S := hpiC.prod hpiD
    have hS_cov : IsCountablySpanning S := by
      refine ⟨fun n ↦ spanningSets ν n ×ˢ spanningSets ν₀ n, fun n ↦
        ⟨spanningSets ν n, ⟨measurableSet_spanningSets ν n, measure_spanningSets_lt_top ν n⟩,
          spanningSets ν₀ n, ⟨measurableSet_spanningSets ν₀ n, measure_spanningSets_lt_top ν₀ n⟩,
          rfl⟩, ?_⟩
      ext ⟨x, y⟩
      simp only [mem_iUnion, mem_prod, mem_univ, iff_true]
      obtain ⟨m, hm⟩ := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ x)
      obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_spanningSets ν₀ ▸ mem_univ y)
      exact ⟨max m n, monotone_spanningSets ν (le_max_left m n) hm,
        monotone_spanningSets ν₀ (le_max_right m n) hn⟩
    have hv_int : ∀ s ∈ S, IntegrableOn (v : α × β → ℝ) s (ν.prod ν₀) := by
      rintro _ ⟨A, ⟨hA, hνA⟩, B, ⟨hB, hν₀B⟩, rfl⟩
      refine integrableOn_Lp_of_measure_ne_top v fact_one_le_two_ennreal.elim ?_
      rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hνA hν₀B).ne
    have hv_zero : ∀ s ∈ S, ∫ p in s, (v : α × β → ℝ) p ∂(ν.prod ν₀) = 0 := by
      rintro _ ⟨A, ⟨hA, hνA⟩, B, ⟨hB, hν₀B⟩, rfl⟩
      exact hv_inner A B hA hB hνA hν₀B
    obtain ⟨v_cov, hv_cov, hcov_u⟩ := hS_cov
    exact Lp.ext ((TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem
      hgen.symm hpi v_cov hv_cov hcov_u (fun n ↦ hv_int _ (hv_cov n)) hv_zero).trans
      (Lp.coeFn_zero ℝ 2 (ν.prod ν₀)).symm)
  rw [horth, Submodule.bot_orthogonal_eq_top]

private noncomputable def sliceToLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ν₀ : Measure β} (u : Lp ℝ 2 (ν.prod ν₀)) (x : α) : Lp ℝ 2 ν₀ := by
  classical
  exact if h : MemLp (fun b ↦ (u : α × β → ℝ) (x, b)) 2 ν₀ then h.toLp _ else 0

private lemma ae_memLp_slice_of_memLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ν₀ : Measure β} [SigmaFinite ν] [SigmaFinite ν₀]
    {f : α × β → ℝ} (hf : MemLp f 2 (ν.prod ν₀)) :
    ∀ᵐ x ∂ν, MemLp (fun b ↦ f (x, b)) 2 ν₀ := by
  let g := hf.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_ae : ∀ᵐ x ∂ν, (fun b ↦ f (x, b)) =ᵐ[ν₀] (fun b ↦ g (x, b)) :=
    Measure.ae_ae_of_ae_prod hf.aestronglyMeasurable.ae_eq_mk
  have hsq : ∀ᵐ x ∂ν, Integrable (fun b ↦ (f (x, b)) ^ 2) ν₀ := hf.integrable_sq.prod_right_ae
  filter_upwards [hg_ae, hsq] with x hx1 hx2
  have hasm : AEStronglyMeasurable (fun b ↦ f (x, b)) ν₀ :=
    (hg_sm.comp_measurable (measurable_prodMk_left (x := x))).aestronglyMeasurable.congr hx1.symm
  exact (memLp_two_iff_integrable_sq hasm).mpr hx2

private lemma sliceToLp_ae_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ν₀ : Measure β} [SigmaFinite ν] [SigmaFinite ν₀]
    (u : Lp ℝ 2 (ν.prod ν₀)) :
    ∀ᵐ x ∂ν, ∃ h : MemLp (fun b ↦ (u : α × β → ℝ) (x, b)) 2 ν₀, sliceToLp u x = h.toLp _ := by
  filter_upwards [ae_memLp_slice_of_memLp (Lp.memLp u)] with x hx
  refine ⟨hx, ?_⟩
  classical
  simp only [sliceToLp]
  split_ifs with h
  · rfl
  · exact absurd hx h

private lemma sliceToLp_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ν₀ : Measure β} [SigmaFinite ν] [SigmaFinite ν₀]
    (u v : Lp ℝ 2 (ν.prod ν₀)) :
    sliceToLp (u + v) =ᵐ[ν] sliceToLp u + sliceToLp v := by
  have hae : ∀ᵐ x ∂ν, (fun b ↦ ((u + v : Lp ℝ 2 (ν.prod ν₀)) : α × β → ℝ) (x, b)) =ᵐ[ν₀]
      (fun b ↦ (u : α × β → ℝ) (x, b) + (v : α × β → ℝ) (x, b)) :=
    Measure.ae_ae_of_ae_prod (Lp.coeFn_add u v)
  filter_upwards [sliceToLp_ae_eq (u + v), sliceToLp_ae_eq u, sliceToLp_ae_eq v, hae]
    with x ⟨huv, euv⟩ ⟨hu, eu⟩ ⟨hv, ev⟩ hx
  rw [Pi.add_apply, euv, eu, ev, ← MemLp.toLp_add hu hv]
  exact toLp_eq_of_ae huv (hu.add hv) hx

private lemma sliceToLp_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ν₀ : Measure β} [SigmaFinite ν] [SigmaFinite ν₀]
    (c : ℝ) (u : Lp ℝ 2 (ν.prod ν₀)) :
    sliceToLp (c • u) =ᵐ[ν] c • sliceToLp u := by
  have hae : ∀ᵐ x ∂ν, (fun b ↦ ((c • u : Lp ℝ 2 (ν.prod ν₀)) : α × β → ℝ) (x, b)) =ᵐ[ν₀]
      (fun b ↦ c * (u : α × β → ℝ) (x, b)) :=
    Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c u)
  filter_upwards [sliceToLp_ae_eq (c • u), sliceToLp_ae_eq u, hae]
    with x ⟨hcu, ecu⟩ ⟨hu, eu⟩ hx
  rw [Pi.smul_apply, ecu, eu, ← MemLp.toLp_const_smul c hu]
  exact toLp_eq_of_ae hcu (hu.const_smul c) hx

private lemma sliceToLp_sub {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ν₀ : Measure β} [SigmaFinite ν] [SigmaFinite ν₀]
    (u v : Lp ℝ 2 (ν.prod ν₀)) :
    sliceToLp (u - v) =ᵐ[ν] sliceToLp u - sliceToLp v := by
  have h1 := sliceToLp_add u (-v)
  have h2 := sliceToLp_smul (-1 : ℝ) v
  filter_upwards [h1, h2] with x hx1 hx2
  have hneg : sliceToLp (-v) x = -sliceToLp v x := by simpa [neg_one_smul] using hx2
  rw [sub_eq_add_neg, hx1, Pi.add_apply, hneg, Pi.sub_apply, sub_eq_add_neg]

private lemma aestronglyMeasurable_sliceToLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ν₀ : Measure β} [SigmaFinite ν] [SigmaFinite ν₀] :
    ∀ u : Lp ℝ 2 (ν.prod ν₀), AEStronglyMeasurable (sliceToLp u) ν := by
  let M : Submodule ℝ (Lp ℝ 2 (ν.prod ν₀)) :=
    { carrier := {u | AEStronglyMeasurable (sliceToLp u) ν}
      zero_mem' := by
        have hz : sliceToLp (0 : Lp ℝ 2 (ν.prod ν₀)) =ᵐ[ν] 0 := by
          have hae := Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℝ 2 (ν.prod ν₀))
          filter_upwards [sliceToLp_ae_eq (0 : Lp ℝ 2 (ν.prod ν₀)), hae] with x ⟨hx, ex⟩ h0
          rw [ex, Pi.zero_apply]
          exact (toLp_eq_of_ae hx MemLp.zero h0).trans
            (Lp.ext ((MemLp.zero : MemLp (0 : β → ℝ) 2 ν₀).coeFn_toLp.trans
              (Lp.coeFn_zero ℝ 2 ν₀).symm))
        exact aestronglyMeasurable_zero.congr hz.symm
      add_mem' := fun {u v} hu hv ↦ (hu.add hv).congr (sliceToLp_add u v).symm
      smul_mem' := fun c {u} hu ↦ (hu.const_smul c).congr (sliceToLp_smul c u).symm }
  have hM_closed : IsClosed (M : Set (Lp ℝ 2 (ν.prod ν₀))) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u v hu hlim
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlim
    have hsubseq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, ‖u (φ n) - v‖ ≤ (1 / 2 : ℝ) ^ n := by
      have h0 : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, ‖u m - v‖ < (1 / 2 : ℝ) ^ n := fun n ↦ by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using
          Metric.tendsto_atTop.mp hlim ((1 / 2 : ℝ) ^ n) (by positivity)
      choose N hN using h0
      let φ : ℕ → ℕ := Nat.rec (N 0) fun n prev ↦ max (prev + 1) (N (n + 1))
      refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_⟩
      · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
      · cases n with
        | zero => exact (hN 0 (N 0) le_rfl).le
        | succ n => exact (hN (n + 1) _ (le_max_right _ _)).le
    obtain ⟨φ, _, hφ⟩ := hsubseq
    have hg_int : ∀ n : ℕ, Integrable
        (fun x ↦ ∫ b, (((u (φ n) - v : Lp ℝ 2 (ν.prod ν₀)) : α × β → ℝ) (x, b)) ^ 2 ∂ν₀) ν ∧
        ∫ x, (∫ b, (((u (φ n) - v : Lp ℝ 2 (ν.prod ν₀)) : α × β → ℝ) (x, b)) ^ 2 ∂ν₀) ∂ν =
          ‖u (φ n) - v‖ ^ 2 := fun n ↦ by
      have hsq : Integrable (fun p : α × β ↦
          (((u (φ n) - v : Lp ℝ 2 (ν.prod ν₀)) : α × β → ℝ) p) ^ 2) (ν.prod ν₀) :=
        (Lp.memLp (u (φ n) - v)).integrable_sq
      refine ⟨hsq.integral_prod_left, ?_⟩
      rw [← integral_prod _ hsq, ← norm_sq_toLp (Lp.memLp (u (φ n) - v)), Lp.toLp_coeFn]
    have hsum_fin : (∫⁻ x, ∑' n : ℕ, ENNReal.ofReal
        (∫ b, (((u (φ n) - v : Lp ℝ 2 (ν.prod ν₀)) : α × β → ℝ) (x, b)) ^ 2 ∂ν₀) ∂ν) < ∞ := by
      have hmeas : ∀ n : ℕ, AEMeasurable (fun x ↦ ENNReal.ofReal
          (∫ b, (((u (φ n) - v : Lp ℝ 2 (ν.prod ν₀)) : α × β → ℝ) (x, b)) ^ 2 ∂ν₀)) ν :=
        fun n ↦ (hg_int n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      rw [lintegral_tsum hmeas]
      calc ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal
            (∫ b, (((u (φ n) - v : Lp ℝ 2 (ν.prod ν₀)) : α × β → ℝ) (x, b)) ^ 2 ∂ν₀) ∂ν
          = ∑' n : ℕ, ENNReal.ofReal (‖u (φ n) - v‖ ^ 2) := by
            congr 1 with n
            rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n).1
              (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _), (hg_int n).2]
        _ ≤ ∑' n : ℕ, ((1 / 4 : ℝ≥0∞) ^ n) := by
            refine tsum_le_tsum (fun n ↦ ?_)
            have hle : ‖u (φ n) - v‖ ^ 2 ≤ (1 / 4 : ℝ) ^ n := by
              calc ‖u (φ n) - v‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) (hφ n) 2
                _ = (1 / 4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have h14 : ENNReal.ofReal ((1 / 4 : ℝ) ^ n) = (1 / 4 : ℝ≥0∞) ^ n := by
              rw [ENNReal.ofReal_pow (by positivity), show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
                ENNReal.ofReal_inv_of_pos (by norm_num)]
              norm_num
            exact (ENNReal.ofReal_le_ofReal hle).trans_eq h14
        _ < ∞ := by
            rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
            exact tsub_pos_of_lt (by norm_num)
    have hae_fin : ∀ᵐ x ∂ν, (∑' n : ℕ, ENNReal.ofReal
        (∫ b, (((u (φ n) - v : Lp ℝ 2 (ν.prod ν₀)) : α × β → ℝ) (x, b)) ^ 2 ∂ν₀)) < ∞ :=
      ae_lt_top' (AEMeasurable.tsum fun n ↦
        (hg_int n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal) hsum_fin.ne
    have hae_sub : ∀ᵐ x ∂ν, ∀ n : ℕ,
        sliceToLp (u (φ n)) x - sliceToLp v x = sliceToLp (u (φ n) - v) x ∧
        ‖sliceToLp (u (φ n) - v) x‖ ^ 2 =
          ∫ b, (((u (φ n) - v : Lp ℝ 2 (ν.prod ν₀)) : α × β → ℝ) (x, b)) ^ 2 ∂ν₀ := by
      rw [ae_all_iff]; intro n
      filter_upwards [sliceToLp_sub (u (φ n)) v, sliceToLp_ae_eq (u (φ n) - v)]
        with x hx ⟨hm, em⟩
      refine ⟨hx.symm, ?_⟩
      rw [em, norm_sq_toLp hm]
    have hae_tend : ∀ᵐ x ∂ν, Tendsto (fun n ↦ sliceToLp (u (φ n)) x) atTop (𝓝 (sliceToLp v x)) := by
      filter_upwards [hae_fin, hae_sub] with x hfin hsub
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have htsum : Tendsto (fun n ↦ ENNReal.ofReal (‖sliceToLp (u (φ n)) x - sliceToLp v x‖ ^ 2))
          atTop (𝓝 0) :=
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne).congr fun n ↦ by
          rw [(hsub n).1, (hsub n).2]
      have hsq : Tendsto (fun n ↦ ‖sliceToLp (u (φ n)) x - sliceToLp v x‖ ^ 2) atTop (𝓝 0) :=
        Metric.tendsto_atTop.mpr fun ε hε ↦ by
          obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp htsum (ENNReal.ofReal (ε / 2))
            (ENNReal.ofReal_pos.mpr (half_pos hε))
          refine ⟨N, fun n hn ↦ ?_⟩
          have hle := (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp (hN n hn)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
          exact hle.trans_lt (half_lt_self hε)
      simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun n ↦ by
        dsimp only [Function.comp_apply]; rw [Real.sqrt_sq (norm_nonneg _)]
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hu (φ n)) hae_tend
  have hG : ∀ w ∈ ({u : Lp ℝ 2 (ν.prod ν₀) |
      ∃ (A : Set α) (B : Set β) (hA : MeasurableSet A) (hB : MeasurableSet B)
        (hνA : ν A < ∞) (hν₀B : ν₀ B < ∞),
        u = indicatorConstLp 2 (hA.prod hB)
          (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hνA hν₀B).ne) (1 : ℝ)}),
      w ∈ M := by
    rintro _ ⟨A, B, hA, hB, hνA, hν₀B, rfl⟩
    have hfin : (ν.prod ν₀) (A ×ˢ B) ≠ ∞ := by
      rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hνA hν₀B).ne
    have hae_ind : ∀ᵐ x ∂ν,
        (fun b ↦ ((indicatorConstLp 2 (hA.prod hB) hfin (1 : ℝ) : Lp ℝ 2 (ν.prod ν₀)) :
          α × β → ℝ) (x, b)) =ᵐ[ν₀]
          (fun b ↦ (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ)) (x, b)) :=
      Measure.ae_ae_of_ae_prod indicatorConstLp_coeFn
    let w₀ : Lp ℝ 2 ν₀ := indicatorConstLp 2 hB hν₀B.ne (1 : ℝ)
    have hslice_ae : sliceToLp (indicatorConstLp 2 (hA.prod hB) hfin (1 : ℝ)) =ᵐ[ν]
        A.indicator (fun _ ↦ w₀) := by
      filter_upwards [sliceToLp_ae_eq (indicatorConstLp 2 (hA.prod hB) hfin (1 : ℝ)), hae_ind]
        with x ⟨hm, em⟩ hx
      rw [em]
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA]
        refine toLp_eq_of_ae hm (memLp_indicator_const 2 hB.nullMeasurableSet 1 (Or.inr hν₀B.ne)) ?_
        filter_upwards [hx] with b hb1
        rw [hb1]
        by_cases hbB : b ∈ B <;> simp [hxA, hbB]
      · rw [Set.indicator_of_notMem hxA]
        refine (toLp_eq_of_ae hm MemLp.zero ?_).trans
          (Lp.ext ((MemLp.zero : MemLp (0 : β → ℝ) 2 ν₀).coeFn_toLp.trans
            (Lp.coeFn_zero ℝ 2 ν₀).symm))
        filter_upwards [hx] with b hb1
        rw [hb1]; simp [hxA]
    exact ((stronglyMeasurable_const.indicator hA).aestronglyMeasurable).congr hslice_ae.symm
  have hle : (Submodule.span ℝ _).topologicalClosure ≤ M :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hG) hM_closed
  rw [dense_span_rect_indicator_Lp ν ν₀] at hle
  exact fun u ↦ hle trivial

private lemma aestronglyMeasurable_toLp_of_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure α} {ν₀ : Measure β} [SigmaFinite ν] [SigmaFinite ν₀]
    {f : α → β → ℝ} (hf_meas : AEStronglyMeasurable (fun q : α × β ↦ f q.1 q.2) (ν.prod ν₀))
    (hf_lp : ∀ x : α, MemLp (f x) 2 ν₀) :
    AEStronglyMeasurable (fun x ↦ (hf_lp x).toLp (f x)) ν := by
  classical
  let g : α × β → ℝ := hf_meas.mk (fun q : α × β ↦ f q.1 q.2)
  have hg_sm : StronglyMeasurable g := hf_meas.stronglyMeasurable_mk
  have hg_ae : ∀ᵐ x ∂ν, (fun b ↦ f x b) =ᵐ[ν₀] (fun b ↦ g (x, b)) :=
    Measure.ae_ae_of_ae_prod hf_meas.ae_eq_mk
  let gn : ℕ → α × β → ℝ := fun n q ↦
    (spanningSets ν n ×ˢ spanningSets ν₀ n).indicator (fun p ↦ clampNat n (g p)) q
  have hgn_lp : ∀ n, MemLp (gn n) 2 (ν.prod ν₀) := fun n ↦ by
    have hS : MeasurableSet (spanningSets ν n ×ˢ spanningSets ν₀ n) :=
      (measurableSet_spanningSets ν n).prod (measurableSet_spanningSets ν₀ n)
    have hfin : (ν.prod ν₀) (spanningSets ν n ×ˢ spanningSets ν₀ n) < ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (measure_spanningSets_lt_top ν n) (measure_spanningSets_lt_top ν₀ n)
    have hsm : StronglyMeasurable (gn n) :=
      ((continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
        hg_sm).indicator hS
    refine (memLp_indicator_const 2 hS.nullMeasurableSet (n : ℝ) (Or.inr hfin.ne)).mono'
      hsm.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    by_cases hq : q ∈ spanningSets ν n ×ˢ spanningSets ν₀ n
    · simp only [gn, Set.indicator_of_mem hq, Real.norm_eq_abs]
      exact abs_clampNat_le_nat n (g q)
    · simp [gn, hq]
  have hgn_x_lp : ∀ n x, MemLp (fun b ↦ gn n (x, b)) 2 ν₀ := fun n x ↦ by
    by_cases hx : x ∈ spanningSets ν n
    · have hS : MeasurableSet (spanningSets ν₀ n) := measurableSet_spanningSets ν₀ n
      have hsm : AEStronglyMeasurable (fun b ↦ gn n (x, b)) ν₀ := by
        have h1 : StronglyMeasurable
            ((spanningSets ν₀ n).indicator (fun b ↦ clampNat n (g (x, b)))) :=
          ((continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
            (hg_sm.comp_measurable (measurable_prodMk_left (x := x)))).indicator hS
        exact h1.aestronglyMeasurable.congr (.of_forall fun b ↦ by
          by_cases hb : b ∈ spanningSets ν₀ n <;> simp [gn, hx, hb, mem_prod])
      refine (memLp_indicator_const 2 hS.nullMeasurableSet (n : ℝ)
          (Or.inr (measure_spanningSets_lt_top ν₀ n).ne)).mono' hsm (.of_forall fun b ↦ ?_)
      by_cases hb : b ∈ spanningSets ν₀ n
      · simp only [gn, Set.indicator_of_mem (mk_mem_prod hx hb), Set.indicator_of_mem hb,
          Real.norm_eq_abs]
        exact abs_clampNat_le_nat n (g (x, b))
      · simp [gn, hb, mem_prod]
    · have h0 : (fun b ↦ gn n (x, b)) = 0 := funext fun b ↦ by simp [gn, hx, mem_prod]
      rw [h0]; exact MemLp.zero
  have hgn_asm : ∀ n, AEStronglyMeasurable (fun x ↦ (hgn_x_lp n x).toLp (fun b ↦ gn n (x, b))) ν :=
    fun n ↦ by
      have hae : sliceToLp ((hgn_lp n).toLp (gn n)) =ᵐ[ν]
          fun x ↦ (hgn_x_lp n x).toLp (fun b ↦ gn n (x, b)) := by
        have hcoe := Measure.ae_ae_of_ae_prod (hgn_lp n).coeFn_toLp
        filter_upwards [sliceToLp_ae_eq ((hgn_lp n).toLp (gn n)), hcoe] with x ⟨hm, em⟩ hbx
        rw [em]; exact toLp_eq_of_ae hm (hgn_x_lp n x) hbx
      exact (aestronglyMeasurable_sliceToLp ((hgn_lp n).toLp (gn n))).congr hae
  have htend : ∀ᵐ x ∂ν,
      Tendsto (fun n ↦ (hgn_x_lp n x).toLp (fun b ↦ gn n (x, b))) atTop
        (𝓝 ((hf_lp x).toLp (f x))) := by
    filter_upwards [hg_ae] with x hx
    have hgx_lp : MemLp (fun b ↦ g (x, b)) 2 ν₀ := (hf_lp x).ae_eq hx
    have hsq_tend : Tendsto (fun n ↦ ∫ b, (gn n (x, b) - g (x, b)) ^ 2 ∂ν₀) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence
        (F := fun n b ↦ (gn n (x, b) - g (x, b)) ^ 2) (f := fun _ ↦ (0 : ℝ))
        (fun b ↦ 4 * (g (x, b)) ^ 2)
        (fun n ↦ ((hgn_x_lp n x).sub hgx_lp).integrable_sq.aestronglyMeasurable)
        (hgx_lp.integrable_sq.const_mul 4)
        (fun n ↦ .of_forall fun b ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle : |gn n (x, b)| ≤ |g (x, b)| := by
            by_cases hxb : (x, b) ∈ spanningSets ν n ×ˢ spanningSets ν₀ n
            · simp only [gn, Set.indicator_of_mem hxb]; exact abs_clampNat_le n (g (x, b))
            · simp [gn, hxb]
          have hab : |gn n (x, b) - g (x, b)| ≤ 2 * |g (x, b)| := (abs_sub _ _).trans (by linarith)
          nlinarith [sq_abs (gn n (x, b) - g (x, b)), sq_abs (g (x, b)),
            abs_nonneg (gn n (x, b) - g (x, b)), abs_nonneg (g (x, b))])
        (.of_forall fun b ↦ by
          obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_mem_spanningSets ν x)
          obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_mem_spanningSets ν₀ b)
          obtain ⟨N₃, hN₃⟩ := clampNat_eventually_eq (g (x, b))
          refine tendsto_const_nhds.congr'
            (eventually_atTop.mpr ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩)
          have h1 : x ∈ spanningSets ν n := hN₁ n (le_trans (le_max_left _ _) hn)
          have h2 : b ∈ spanningSets ν₀ n :=
            hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
          have h3 : clampNat n (g (x, b)) = g (x, b) :=
            hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
          simp [gn, Set.indicator_of_mem (mk_mem_prod h1 h2), h3])
    rw [toLp_eq_of_ae (hf_lp x) hgx_lp hx]
    exact tendsto_toLp_of_sq (fun n ↦ hgn_x_lp n x) hgx_lp hsq_tend
  exact aestronglyMeasurable_of_tendsto_ae atTop hgn_asm htend

private lemma integrable_toLp_of_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ν₀ : Measure β} [SigmaFinite ν] [SigmaFinite ν₀]
    {f : α → β → ℝ} (hf_meas : AEStronglyMeasurable (fun q : α × β ↦ f q.1 q.2) (ν.prod ν₀))
    (hf_lp : ∀ x : α, MemLp (f x) 2 ν₀)
    (hf_int : Integrable (fun x ↦ Real.sqrt (∫ b, (f x b) ^ 2 ∂ν₀)) ν) :
    Integrable (fun x ↦ (hf_lp x).toLp (f x)) ν := by
  refine ⟨aestronglyMeasurable_toLp_of_prod hf_meas hf_lp, ?_⟩
  have heq : (fun x ↦ ‖(hf_lp x).toLp (f x)‖ₑ) =
      fun x ↦ ‖Real.sqrt (∫ b, (f x b) ^ 2 ∂ν₀)‖ₑ := funext fun x ↦ by
    rw [← eNorm_norm, norm_toLp_eq_sqrt (hf_lp x)]
  change ∫⁻ x, ‖(hf_lp x).toLp (f x)‖ₑ ∂ν < ∞
  rw [heq]
  exact hf_int.hasFiniteIntegral

private lemma lp_bochner_integral_ae_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ν₀ : Measure β} [SigmaFinite ν] [SigmaFinite ν₀]
    {f : α → β → ℝ} (hf_meas : AEStronglyMeasurable (fun q : α × β ↦ f q.1 q.2) (ν.prod ν₀))
    (hf_lp : ∀ x : α, MemLp (f x) 2 ν₀)
    (hf_int : Integrable (fun x ↦ Real.sqrt (∫ b, (f x b) ^ 2 ∂ν₀)) ν) :
    MemLp (fun b ↦ ∫ x, f x b ∂ν) 2 ν₀ ∧
      ((∫ x, (hf_lp x).toLp (f x) ∂ν : Lp ℝ 2 ν₀) : β → ℝ) =ᵐ[ν₀] (fun b ↦ ∫ x, f x b ∂ν) := by
  let u : α → Lp ℝ 2 ν₀ := fun x ↦ (hf_lp x).toLp (f x)
  have hu_int : Integrable u ν := integrable_toLp_of_prod hf_meas hf_lp hf_int
  let U : Lp ℝ 2 ν₀ := ∫ x, u x ∂ν
  have hE_fub : ∀ (E : Set β) (hE : MeasurableSet E) (hE_fin : ν₀ E < ∞),
      Integrable (fun q : α × β ↦ f q.1 q.2) (ν.prod (ν₀.restrict E)) ∧
      IntegrableOn (fun b ↦ ∫ x, f x b ∂ν) E ν₀ ∧
      ∫ b in E, (U : β → ℝ) b ∂ν₀ = ∫ b in E, (∫ x, f x b ∂ν) ∂ν₀ := by
    intro E hE hE_fin
    have _ : IsFiniteMeasure (ν₀.restrict E) := ⟨by simpa using hE_fin⟩
    have hmeasE : AEStronglyMeasurable (fun q : α × β ↦ f q.1 q.2) (ν.prod (ν₀.restrict E)) :=
      hf_meas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hint_x : ∀ x : α, Integrable (f x) (ν₀.restrict E) := fun x ↦
      ((hf_lp x).mono_measure Measure.restrict_le_self).integrable one_le_two
    have hnorm_bound : ∀ x : α,
        ∫ b in E, ‖f x b‖ ∂ν₀ ≤ Real.sqrt ((ν₀ E).toReal) * Real.sqrt (∫ b, (f x b) ^ 2 ∂ν₀) :=
      fun x ↦ by
        have hlpE : MemLp (fun b ↦ ‖f x b‖) 2 (ν₀.restrict E) :=
          ((hf_lp x).mono_measure Measure.restrict_le_self).norm
        let ind : Lp ℝ 2 (ν₀.restrict E) :=
          indicatorConstLp 2 hE (by simpa using hE_fin.ne) (1 : ℝ)
        have hinner : ∫ b in E, ‖f x b‖ ∂ν₀ = ⟪ind, hlpE.toLp (fun b ↦ ‖f x b‖)⟫ := by
          rw [L2.inner_indicatorConstLp_one hE (by simpa using hE_fin.ne)]
          rw [Measure.restrict_restrict hE, inter_self]
          exact (integral_congr_ae hlpE.coeFn_toLp).symm
        have hcs : ⟪ind, hlpE.toLp (fun b ↦ ‖f x b‖)⟫ ≤
            ‖ind‖ * ‖hlpE.toLp (fun b ↦ ‖f x b‖)‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        have hind_norm : ‖ind‖ = Real.sqrt ((ν₀ E).toReal) := by
          rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
          simp [Measure.real_def, Real.sqrt_eq_rpow]
        have hnorm_le : ‖hlpE.toLp (fun b ↦ ‖f x b‖)‖ ≤ Real.sqrt (∫ b, (f x b) ^ 2 ∂ν₀) := by
          rw [norm_toLp_eq_sqrt hlpE]
          refine Real.sqrt_le_sqrt ?_
          calc ∫ b in E, ‖f x b‖ ^ 2 ∂ν₀ = ∫ b in E, (f x b) ^ 2 ∂ν₀ :=
                integral_congr_ae (.of_forall fun b ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
            _ ≤ ∫ b, (f x b) ^ 2 ∂ν₀ :=
                setIntegral_le_integral (hf_lp x).integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
        rw [hinner]
        exact hcs.trans (by
          rw [hind_norm]
          exact mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _))
    have hint_norm : Integrable (fun x ↦ ∫ b in E, ‖f x b‖ ∂ν₀) ν := by
      have hasm : AEStronglyMeasurable (fun x ↦ ∫ b in E, ‖f x b‖ ∂ν₀) ν :=
        hmeasE.norm.integral_prod_right'
      exact (hf_int.const_mul (Real.sqrt ((ν₀ E).toReal))).mono' hasm
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact hnorm_bound x)
    have hprod_int : Integrable (fun q : α × β ↦ f q.1 q.2) (ν.prod (ν₀.restrict E)) :=
      (integrable_prod_iff hmeasE).mpr ⟨.of_forall hint_x, hint_norm⟩
    have hswap := integral_integral_swap hprod_int
    have hint_right : IntegrableOn (fun b ↦ ∫ x, f x b ∂ν) E ν₀ := hprod_int.integral_prod_right
    let L : Lp ℝ 2 ν₀ →L[ℝ] ℝ := innerSL ℝ (indicatorConstLp 2 hE hE_fin.ne (1 : ℝ))
    have hL_apply : ∀ w : Lp ℝ 2 ν₀, L w = ∫ b in E, (w : β → ℝ) b ∂ν₀ := fun w ↦ by
      change ⟪indicatorConstLp 2 hE hE_fin.ne (1 : ℝ), w⟫ = _
      exact L2.inner_indicatorConstLp_one hE hE_fin.ne w
    have hL_comm : L U = ∫ x, L (u x) ∂ν := (ContinuousLinearMap.integral_comp_comm L hu_int).symm
    have hLu : ∀ x : α, L (u x) = ∫ b in E, f x b ∂ν₀ := fun x ↦ by
      rw [hL_apply]
      exact integral_congr_ae ((hf_lp x).coeFn_toLp.restrict)
    refine ⟨hprod_int, hint_right, ?_⟩
    rw [← hL_apply U, hL_comm]
    simp_rw [hLu]
    exact hswap
  have hae_Bn : ∀ n : ℕ, ((U : β → ℝ)) =ᵐ[ν₀.restrict (spanningSets ν₀ n)]
      (fun b ↦ ∫ x, f x b ∂ν) := fun n ↦ by
    let Bn := spanningSets ν₀ n
    have hBn_m : MeasurableSet Bn := measurableSet_spanningSets ν₀ n
    have hBn_fin : ν₀ Bn < ∞ := measure_spanningSets_lt_top ν₀ n
    have hU_on : Integrable (U : β → ℝ) (ν₀.restrict Bn) :=
      integrableOn_Lp_of_measure_ne_top U fact_one_le_two_ennreal.elim hBn_fin.ne
    have hF_on : Integrable (fun b ↦ ∫ x, f x b ∂ν) (ν₀.restrict Bn) :=
      (hE_fub Bn hBn_m hBn_fin).2.1
    refine Integrable.ae_eq_of_forall_setIntegral_eq (U : β → ℝ) (fun b ↦ ∫ x, f x b ∂ν)
      hU_on hF_on fun S hS _ ↦ ?_
    rw [Measure.restrict_restrict hS]
    exact (hE_fub (S ∩ Bn) (hS.inter hBn_m)
      ((measure_mono inter_subset_right).trans_lt hBn_fin)).2.2
  have hae : (U : β → ℝ) =ᵐ[ν₀] (fun b ↦ ∫ x, f x b ∂ν) := by
    have h1 := (ae_eq_restrict_iUnion_iff (spanningSets ν₀) (U : β → ℝ)
      (fun b ↦ ∫ x, f x b ∂ν)).mpr hae_Bn
    rwa [iUnion_spanningSets, Measure.restrict_univ] at h1
  exact ⟨(Lp.memLp U).ae_eq hae, hae⟩

end PrivateLpBochnerHelpers

section StochasticFubini

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **Bochner-integral closure of predictable Walsh integrands**: if `H : α → ℝ × ℝ → Ω → ℝ`
is a family of predictable whole-line Walsh integrands parameterized by a $\sigma$-finite measure
space `(α, ν)`, jointly a.e. strongly measurable on `ν.prod (posHalfLineSpaceTimeMeasure.prod μ)`,
and satisfies `∫ x, √(∫ q, H x q.1 q.2 ^ 2) ∂ν < ∞`, then `fun z ω ↦ ∫ x, H x z ω ∂ν` is
itself a predictable whole-line Walsh integrand. -/
theorem IsLinePredictableWalshIntegrand.bochner_integral
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [SigmaFinite ν]
    {μ : Measure Ω} [SigmaFinite μ] {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {H : α → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ x : α, IsLinePredictableWalshIntegrand μ ℱ T (H x))
    (hH_meas : AEStronglyMeasurable (fun q : α × ((ℝ × ℝ) × Ω) ↦ H q.1 q.2.1 q.2.2)
      (ν.prod (posHalfLineSpaceTimeMeasure.prod μ)))
    (hH_int : Integrable (fun x ↦
      Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) ν) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ∫ x, H x z ω ∂ν) := by
  let ν₀ := posHalfLineSpaceTimeMeasure.prod μ
  let f : α → (ℝ × ℝ) × Ω → ℝ := fun x p ↦ H x p.1 p.2
  have hf_lp : ∀ x : α, MemLp (f x) 2 ν₀ := fun x ↦ (hH x).1
  have hu_int : Integrable (fun x ↦ (hf_lp x).toLp (f x)) ν :=
    integrable_toLp_of_prod hH_meas hf_lp hH_int
  let v : α → lineWalshPredictableSubspace μ ℱ T := fun x ↦ ⟨(hf_lp x).toLp (f x), (hH x).2⟩
  have hv_int : Integrable v ν :=
    ⟨Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp hu_int.aestronglyMeasurable,
      hu_int.hasFiniteIntegral⟩
  have _ : CompleteSpace (lineWalshPredictableSubspace μ ℱ T) := by
    rw [lineWalshPredictableSubspace_def]
    exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hcomm : (∫ x, (hf_lp x).toLp (f x) ∂ν : Lp ℝ 2 ν₀) =
      ((∫ x, v x ∂ν : lineWalshPredictableSubspace μ ℱ T) : Lp ℝ 2 ν₀) := by
    change ∫ x, (lineWalshPredictableSubspace μ ℱ T).subtypeL (v x) ∂ν =
      (lineWalshPredictableSubspace μ ℱ T).subtypeL (∫ x, v x ∂ν)
    exact ContinuousLinearMap.integral_comp_comm _ hv_int
  obtain ⟨hmem, hae⟩ := lp_bochner_integral_ae_eq hH_meas hf_lp hH_int
  have hmem' : MemLp (Function.uncurry fun z ω ↦ ∫ x, H x z ω ∂ν) 2 ν₀ := hmem
  refine ⟨hmem', ?_⟩
  have hU_eq : hmem'.toLp (Function.uncurry fun z ω ↦ ∫ x, H x z ω ∂ν) =
      ((∫ x, v x ∂ν : lineWalshPredictableSubspace μ ℱ T) : Lp ℝ 2 ν₀) := by
    rw [← hcomm]
    exact Lp.ext (hmem'.coeFn_toLp.trans hae.symm)
  rw [hU_eq]
  exact (∫ x, v x ∂ν).2

/-- **Hilbert-space stochastic Fubini commutation** for any integrable family of predictable
whole-line Walsh integrands in the closed subspace `lineWalshPredictableSubspace μ ℱ T`. -/
theorem IsLineWalshIntegralFor.stochastic_fubini_lp_of_integrable
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : α → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ x : α, IsLinePredictableWalshIntegrand μ ℱ T (H x))
    (hu : Integrable (fun x ↦
      (⟨(hH x).1.toLp (Function.uncurry (H x)), (hH x).2⟩ :
        lineWalshPredictableSubspace μ ℱ T)) ν) :
    ∫ x, IsLineWalshIntegralFor.toLinearIsometry hJ
        ⟨(hH x).1.toLp (Function.uncurry (H x)), (hH x).2⟩ ∂ν =
      IsLineWalshIntegralFor.toLinearIsometry hJ
        (∫ x, (⟨(hH x).1.toLp (Function.uncurry (H x)), (hH x).2⟩ :
          lineWalshPredictableSubspace μ ℱ T) ∂ν) := by
  have _ : CompleteSpace (lineWalshPredictableSubspace μ ℱ T) := by
    rw [lineWalshPredictableSubspace_def]
    exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact ContinuousLinearMap.integral_comp_comm
    (IsLineWalshIntegralFor.toLinearIsometry hJ).toContinuousLinearMap hu

/-- **`L²(μ)`-valued stochastic Fubini theorem**: for any $\sigma$-finite measure space `(α, ν)`
and jointly measurable predictable family `H : α → ℝ × ℝ → Ω → ℝ` with
`∫ x, √(∫ q, H x q.1 q.2 ^ 2) ∂ν < ∞`, the Bochner integral `fun z ω ↦ ∫ x, H x z ω ∂ν` is
predictable and its Walsh stochastic integral agrees almost surely with the `L²(μ)`-valued
Bochner integral `∫ x, toLp (J (H x)) ∂ν`. -/
theorem IsLineWalshIntegralFor.stochastic_fubini_lp
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [SigmaFinite ν]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : α → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ x : α, IsLinePredictableWalshIntegrand μ ℱ T (H x))
    (hH_meas : AEStronglyMeasurable (fun q : α × ((ℝ × ℝ) × Ω) ↦ H q.1 q.2.1 q.2.2)
      (ν.prod (posHalfLineSpaceTimeMeasure.prod μ)))
    (hH_int : Integrable (fun x ↦
      Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) ν) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ∫ x, H x z ω ∂ν) ∧
      ((∫ x, (hJ.isometry (H x) (hH x)).1.toLp (J (H x)) ∂ν : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
        J (fun z ω ↦ ∫ x, H x z ω ∂ν) := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ν₀ := posHalfLineSpaceTimeMeasure.prod μ
  let f : α → (ℝ × ℝ) × Ω → ℝ := fun x p ↦ H x p.1 p.2
  have hf_lp : ∀ x : α, MemLp (f x) 2 ν₀ := fun x ↦ (hH x).1
  have hu_int : Integrable (fun x ↦ (hf_lp x).toLp (f x)) ν :=
    integrable_toLp_of_prod hH_meas hf_lp hH_int
  let v : α → lineWalshPredictableSubspace μ ℱ T := fun x ↦ ⟨(hf_lp x).toLp (f x), (hH x).2⟩
  have hv_int : Integrable v ν :=
    ⟨Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp hu_int.aestronglyMeasurable,
      hu_int.hasFiniteIntegral⟩
  have _ : CompleteSpace (lineWalshPredictableSubspace μ ℱ T) := by
    rw [lineWalshPredictableSubspace_def]
    exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hcomm_sub : (∫ x, (hf_lp x).toLp (f x) ∂ν : Lp ℝ 2 ν₀) =
      ((∫ x, v x ∂ν : lineWalshPredictableSubspace μ ℱ T) : Lp ℝ 2 ν₀) := by
    change ∫ x, (lineWalshPredictableSubspace μ ℱ T).subtypeL (v x) ∂ν =
      (lineWalshPredictableSubspace μ ℱ T).subtypeL (∫ x, v x ∂ν)
    exact ContinuousLinearMap.integral_comp_comm _ hv_int
  have hint : IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ∫ x, H x z ω ∂ν) :=
    IsLinePredictableWalshIntegrand.bochner_integral hH hH_meas hH_int
  refine ⟨hint, ?_⟩
  obtain ⟨_, hae⟩ := lp_bochner_integral_ae_eq hH_meas hf_lp hH_int
  have hV_eq : (∫ x, v x ∂ν : lineWalshPredictableSubspace μ ℱ T) =
      ⟨hint.1.toLp (Function.uncurry fun z ω ↦ ∫ x, H x z ω ∂ν), hint.2⟩ :=
    Subtype.ext (Lp.ext (by
      rw [← hcomm_sub]
      exact hae.trans hint.1.coeFn_toLp.symm))
  have hJ_eq : ∀ x : α,
      (hJ.isometry (H x) (hH x)).1.toLp (J (H x)) =
        IsLineWalshIntegralFor.toLinearIsometry hJ (v x) :=
    fun x ↦ Lp.ext ((hJ.isometry (H x) (hH x)).1.coeFn_toLp.trans
      (IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ (hH x)).symm)
  have hI_comm : ∫ x, (hJ.isometry (H x) (hH x)).1.toLp (J (H x)) ∂ν =
      IsLineWalshIntegralFor.toLinearIsometry hJ
        ⟨hint.1.toLp (Function.uncurry fun z ω ↦ ∫ x, H x z ω ∂ν), hint.2⟩ := by
    rw [show (fun x ↦ (hJ.isometry (H x) (hH x)).1.toLp (J (H x))) =
        fun x ↦ IsLineWalshIntegralFor.toLinearIsometry hJ (v x) from funext hJ_eq]
    change ∫ x, (IsLineWalshIntegralFor.toLinearIsometry hJ).toContinuousLinearMap (v x) ∂ν =
      (IsLineWalshIntegralFor.toLinearIsometry hJ).toContinuousLinearMap
        ⟨hint.1.toLp (Function.uncurry fun z ω ↦ ∫ x, H x z ω ∂ν), hint.2⟩
    rw [ContinuousLinearMap.integral_comp_comm
      (IsLineWalshIntegralFor.toLinearIsometry hJ).toContinuousLinearMap hv_int, hV_eq]
  rw [hI_comm]
  exact IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hint

/-- **Stochastic Fubini theorem on $\sigma$-finite parameter spaces**: for any $\sigma$-finite
measure space `(α, ν)`, jointly measurable predictable family `H : α → ℝ × ℝ → Ω → ℝ` with
`∫ x, √(∫ q, H x q.1 q.2 ^ 2) ∂ν < ∞`, and jointly measurable version `(x, ω) ↦ J (H x) ω`,
the Bochner integral `fun z ω ↦ ∫ x, H x z ω ∂ν` is predictable and satisfies
`(fun ω ↦ ∫ x, J (H x) ω ∂ν) =ᵐ[μ] J (fun z ω ↦ ∫ x, H x z ω ∂ν)`. -/
theorem IsLineWalshIntegralFor.stochastic_fubini_sigmaFinite
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [SigmaFinite ν]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : α → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ x : α, IsLinePredictableWalshIntegrand μ ℱ T (H x))
    (hH_meas : AEStronglyMeasurable (fun q : α × ((ℝ × ℝ) × Ω) ↦ H q.1 q.2.1 q.2.2)
      (ν.prod (posHalfLineSpaceTimeMeasure.prod μ)))
    (hH_int : Integrable (fun x ↦
      Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) ν)
    (hJH_meas : AEStronglyMeasurable (fun q : α × Ω ↦ J (H q.1) q.2) (ν.prod μ)) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ∫ x, H x z ω ∂ν) ∧
      (fun ω ↦ ∫ x, J (H x) ω ∂ν) =ᵐ[μ] J (fun z ω ↦ ∫ x, H x z ω ∂ν) := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨hint, hlp⟩ := IsLineWalshIntegralFor.stochastic_fubini_lp hJ hH hH_meas hH_int
  have hJH_lp : ∀ x : α, MemLp (J (H x)) 2 μ := fun x ↦ (hJ.isometry (H x) (hH x)).1
  have hJH_int : Integrable (fun x ↦ Real.sqrt (∫ ω, (J (H x) ω) ^ 2 ∂μ)) ν :=
    hH_int.congr (.of_forall fun x ↦ by dsimp only; rw [(hJ.isometry (H x) (hH x)).2.2])
  obtain ⟨_, hae_JH⟩ := lp_bochner_integral_ae_eq hJH_meas hJH_lp hJH_int
  exact ⟨hint, hae_JH.symm.trans hlp⟩

/-- **Stochastic Fubini theorem on finite measure spaces from Hilbert-space integrability**:
specializes `stochastic_fubini_sigmaFinite` when the predictable family is integrable as a map
into `lineWalshPredictableSubspace μ ℱ T`. -/
theorem IsLineWalshIntegralFor.stochastic_fubini_finiteMeasure_of_integrable
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : α → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ x : α, IsLinePredictableWalshIntegrand μ ℱ T (H x))
    (hH_meas : AEStronglyMeasurable (fun q : α × ((ℝ × ℝ) × Ω) ↦ H q.1 q.2.1 q.2.2)
      (ν.prod (posHalfLineSpaceTimeMeasure.prod μ)))
    (hu : Integrable (fun x ↦
      (⟨(hH x).1.toLp (Function.uncurry (H x)), (hH x).2⟩ :
        lineWalshPredictableSubspace μ ℱ T)) ν)
    (hJH_meas : AEStronglyMeasurable (fun q : α × Ω ↦ J (H q.1) q.2) (ν.prod μ)) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ∫ x, H x z ω ∂ν) ∧
      (fun ω ↦ ∫ x, J (H x) ω ∂ν) =ᵐ[μ] J (fun z ω ↦ ∫ x, H x z ω ∂ν) := by
  have hH_int : Integrable (fun x ↦
      Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) ν :=
    hu.norm.congr (.of_forall fun x ↦ by
      change ‖(hH x).1.toLp (Function.uncurry (H x))‖ = _
      exact norm_toLp_eq_sqrt (hH x).1)
  exact IsLineWalshIntegralFor.stochastic_fubini_sigmaFinite hJ hH hH_meas hH_int hJH_meas

/-- **Stochastic Fubini theorem on finite measure spaces**: for any finite measure space `(α, ν)`,
jointly measurable predictable family `H : α → ℝ × ℝ → Ω → ℝ` with
`∫ x, √(∫ q, H x q.1 q.2 ^ 2) ∂ν < ∞`, and jointly measurable `(x, ω) ↦ J (H x) ω`,
the Bochner integral `fun z ω ↦ ∫ x, H x z ω ∂ν` is predictable and commutes almost surely with
`J`. -/
theorem IsLineWalshIntegralFor.stochastic_fubini_finiteMeasure
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : α → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ x : α, IsLinePredictableWalshIntegrand μ ℱ T (H x))
    (hH_meas : AEStronglyMeasurable (fun q : α × ((ℝ × ℝ) × Ω) ↦ H q.1 q.2.1 q.2.2)
      (ν.prod (posHalfLineSpaceTimeMeasure.prod μ)))
    (hH_int : Integrable (fun x ↦
      Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) ν)
    (hJH_meas : AEStronglyMeasurable (fun q : α × Ω ↦ J (H q.1) q.2) (ν.prod μ)) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ∫ x, H x z ω ∂ν) ∧
      (fun ω ↦ ∫ x, J (H x) ω ∂ν) =ᵐ[μ] J (fun z ω ↦ ∫ x, H x z ω ∂ν) :=
  IsLineWalshIntegralFor.stochastic_fubini_sigmaFinite hJ hH hH_meas hH_int hJH_meas

private lemma aestronglyMeasurable_prod_of_countable {α β : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {ν : Measure α} {ν₀ : Measure β}
    {g : α → β → ℝ} (hg : ∀ x : α, AEStronglyMeasurable (g x) ν₀) :
    AEStronglyMeasurable (fun q : α × β ↦ g q.1 q.2) (ν.prod ν₀) := by
  let e := Encodable.ofCountable α
  let term : ℕ → α × β → ℝ := fun k q ↦
    match @Encodable.decode₂ α e k with
    | none => 0
    | some x => ({x} ×ˢ (univ : Set β)).indicator (fun p ↦ g x p.2) q
  let S : ℕ → α × β → ℝ := fun n q ↦ ∑ k ∈ Finset.range n, term k q
  have hterm_asm : ∀ k : ℕ, AEStronglyMeasurable (term k) (ν.prod ν₀) := fun k ↦ by
    dsimp only [term]
    cases hdec : @Encodable.decode₂ α e k with
    | none => exact aestronglyMeasurable_zero
    | some x =>
      exact ((hg x).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator
        ((measurableSet_singleton x).prod MeasurableSet.univ)
  have hS_asm : ∀ n, AEStronglyMeasurable (S n) (ν.prod ν₀) := fun n ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hterm_asm k
  have htend : ∀ᵐ q ∂(ν.prod ν₀), Tendsto (fun n ↦ S n q) atTop (𝓝 (g q.1 q.2)) :=
    .of_forall fun q ↦ by
      let m := e.encode q.1
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩)
      have hm : m ∈ Finset.range n :=
        Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hn)
      dsimp only [S]
      rw [Finset.sum_eq_single m
        (fun k _ hkm ↦ by
          dsimp only [term]
          cases hdec : @Encodable.decode₂ α e k with
          | none => rfl
          | some x =>
            have hne : q ∉ ({x} ×ˢ (univ : Set β)) := fun hmem ↦ hkm (by
              have hqx : q.1 = x := hmem.1
              have hx : @Encodable.decode₂ α e k = some q.1 := hqx ▸ hdec
              exact (@Encodable.decode₂_eq_some α e k q.1).mp hx |>.symm)
            simp [Set.indicator_of_notMem hne])
        (fun hm' ↦ absurd hm hm')]
      simp [term, m, @Encodable.decode₂_encode α e q.1]
  exact aestronglyMeasurable_of_tendsto_ae atTop hS_asm htend

/-- **Countable-parameter stochastic Fubini theorem**: on any countable discrete $\sigma$-finite
measure space `(α, ν)`, joint measurability of `H` and `J (H ·)` holds automatically, so
`∫ x, H x ∂ν` is predictable and commutes with `J` whenever
`∫ x, √(∫ q, H x q.1 q.2 ^ 2) ∂ν < ∞`. -/
theorem IsLineWalshIntegralFor.stochastic_fubini_countable
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {ν : Measure α} [SigmaFinite ν]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : α → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ x : α, IsLinePredictableWalshIntegrand μ ℱ T (H x))
    (hH_int : Integrable (fun x ↦
      Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) ν) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ∫ x, H x z ω ∂ν) ∧
      (fun ω ↦ ∫ x, J (H x) ω ∂ν) =ᵐ[μ] J (fun z ω ↦ ∫ x, H x z ω ∂ν) := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hH_meas : AEStronglyMeasurable (fun q : α × ((ℝ × ℝ) × Ω) ↦ H q.1 q.2.1 q.2.2)
      (ν.prod (posHalfLineSpaceTimeMeasure.prod μ)) :=
    aestronglyMeasurable_prod_of_countable fun x ↦ (hH x).1.aestronglyMeasurable
  have hJH_meas : AEStronglyMeasurable (fun q : α × Ω ↦ J (H q.1) q.2) (ν.prod μ) :=
    aestronglyMeasurable_prod_of_countable fun x ↦ (hJ.isometry (H x) (hH x)).1.aestronglyMeasurable
  exact IsLineWalshIntegralFor.stochastic_fubini_sigmaFinite hJ hH hH_meas hH_int hJH_meas

/-- **Signed-density stochastic Fubini theorem** against Lebesgue measure on $\mathbb{R}$:
for an a.e. strongly measurable signed density `φ : ℝ → ℝ` and jointly measurable predictable
family `H : ℝ → ℝ × ℝ → Ω → ℝ` satisfying `∫ x, |φ x| * √(∫ q, H x q.1 q.2 ^ 2) < ∞` with
jointly measurable `(x, ω) ↦ J (H x) ω`, `fun z ω ↦ ∫ x, φ x * H x z ω` is predictable and
`(fun ω ↦ ∫ x, φ x * J (H x) ω) =ᵐ[μ] J (fun z ω ↦ ∫ x, φ x * H x z ω)`. -/
theorem IsLineWalshIntegralFor.stochastic_fubini_signedDensity
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {φ : ℝ → ℝ} (hφ : AEStronglyMeasurable φ (volume : Measure ℝ))
    {H : ℝ → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ x : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (H x))
    (hH_meas : AEStronglyMeasurable (fun q : ℝ × ((ℝ × ℝ) × Ω) ↦ H q.1 q.2.1 q.2.2)
      ((volume : Measure ℝ).prod (posHalfLineSpaceTimeMeasure.prod μ)))
    (hH_bound : Integrable (fun x ↦
      |φ x| * Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)))
      (volume : Measure ℝ))
    (hJH_meas : AEStronglyMeasurable (fun q : ℝ × Ω ↦ J (H q.1) q.2)
      ((volume : Measure ℝ).prod μ)) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ∫ x, φ x * H x z ω) ∧
      (fun ω ↦ ∫ x, φ x * J (H x) ω) =ᵐ[μ] J (fun z ω ↦ ∫ x, φ x * H x z ω) := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let H' : ℝ → ℝ × ℝ → Ω → ℝ := fun x z ω ↦ φ x * H x z ω
  have hH' : ∀ x : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (H' x) := fun x ↦
    isLinePredictableWalshIntegrand_smul (φ x) (hH x)
  have hH'_meas : AEStronglyMeasurable (fun q : ℝ × ((ℝ × ℝ) × Ω) ↦ H' q.1 q.2.1 q.2.2)
      ((volume : Measure ℝ).prod (posHalfLineSpaceTimeMeasure.prod μ)) :=
    (hφ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul hH_meas
  have hH'_int : Integrable (fun x ↦
      Real.sqrt (∫ q, H' x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)))
      (volume : Measure ℝ) :=
    hH_bound.congr (.of_forall fun x ↦ by
      dsimp only
      have hsq : ∫ q, H' x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) =
          φ x ^ 2 * ∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
        simp_rw [H', mul_pow, integral_const_mul]
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs])
  obtain ⟨hint, hlp⟩ := IsLineWalshIntegralFor.stochastic_fubini_lp hJ hH' hH'_meas hH'_int
  let g : ℝ → Ω → ℝ := fun x ω ↦ φ x * J (H x) ω
  have hg_meas : AEStronglyMeasurable (fun q : ℝ × Ω ↦ g q.1 q.2) ((volume : Measure ℝ).prod μ) :=
    (hφ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul hJH_meas
  have hg_lp : ∀ x : ℝ, MemLp (g x) 2 μ := fun x ↦
    ((hJ.isometry (H x) (hH x)).1).const_mul (φ x)
  have hg_int : Integrable (fun x ↦ Real.sqrt (∫ ω, (g x ω) ^ 2 ∂μ)) (volume : Measure ℝ) :=
    hH_bound.congr (.of_forall fun x ↦ by
      dsimp only
      have hsq : ∫ ω, (g x ω) ^ 2 ∂μ =
          φ x ^ 2 * ∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
        simp_rw [g, mul_pow, integral_const_mul, (hJ.isometry (H x) (hH x)).2.2]
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs])
  obtain ⟨_, hae_g⟩ := lp_bochner_integral_ae_eq hg_meas hg_lp hg_int
  have h_toLp_eq : ∀ x : ℝ,
      (hg_lp x).toLp (g x) = (hJ.isometry (H' x) (hH' x)).1.toLp (J (H' x)) := fun x ↦ by
    refine Lp.ext ?_
    filter_upwards [(hg_lp x).coeFn_toLp, (hJ.isometry (H' x) (hH' x)).1.coeFn_toLp,
      hJ.map_smul (φ x) (H x) (hH x)] with ω h1 h2 h3
    rw [h1, h2]
    exact h3.symm
  refine ⟨hint, hae_g.symm.trans ?_⟩
  simp_rw [h_toLp_eq]
  exact hlp

/-- **Compactly supported continuous-density stochastic Fubini corollary**: for any continuous
compactly supported weight `φ : ℝ → ℝ` and jointly measurable predictable family
`H : ℝ → ℝ × ℝ → Ω → ℝ` whose `L²` norm is integrable on `tsupport φ`,
`fun z ω ↦ ∫ x, φ x * H x z ω` is predictable and commutes almost surely with `J`. -/
theorem IsLineWalshIntegralFor.stochastic_fubini_compactSupport
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {H : ℝ → ℝ × ℝ → Ω → ℝ}
    (hH : ∀ x : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (H x))
    (hH_meas : AEStronglyMeasurable (fun q : ℝ × ((ℝ × ℝ) × Ω) ↦ H q.1 q.2.1 q.2.2)
      ((volume : Measure ℝ).prod (posHalfLineSpaceTimeMeasure.prod μ)))
    (hH_bound : IntegrableOn (fun x ↦
      Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)))
      (tsupport φ) (volume : Measure ℝ))
    (hJH_meas : AEStronglyMeasurable (fun q : ℝ × Ω ↦ J (H q.1) q.2)
      ((volume : Measure ℝ).prod μ)) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ∫ x, φ x * H x z ω) ∧
      (fun ω ↦ ∫ x, φ x * J (H x) ω) =ᵐ[μ] J (fun z ω ↦ ∫ x, φ x * H x z ω) := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hbound_int : Integrable (fun x ↦
      |φ x| * Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)))
      (volume : Measure ℝ) := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨C, hC⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_cont.continuousOn
      have hasm : AEStronglyMeasurable (fun x ↦
          |φ x| * Real.sqrt (∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)))
          (volume : Measure ℝ) := by
        have hsq : AEStronglyMeasurable (fun x ↦
            ∫ q, H x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)) (volume : Measure ℝ) :=
          (hH_meas.pow 2).integral_prod_right'
        exact (continuous_abs.comp hφ_cont).aestronglyMeasurable.mul
          (Real.continuous_sqrt.comp_aestronglyMeasurable hsq)
      have hdom : Integrable (fun x ↦
          (tsupport φ).indicator (fun y ↦ C *
            Real.sqrt (∫ q, H y q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) x)
          (volume : Measure ℝ) :=
        (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr (hH_bound.const_mul C)
      refine hdom.mono' hasm (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
      by_cases hx : x ∈ tsupport φ
      · rw [Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC x hx)
          (Real.sqrt_nonneg _)
      · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hφx, hx]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hφ0 : φ = 0 := by
        ext x
        by_contra h
        have hmem : x ∈ tsupport φ := subset_tsupport φ h
        rw [hne] at hmem
        exact hmem
      simp [hφ0]
  exact IsLineWalshIntegralFor.stochastic_fubini_signedDensity hJ
    hφ_cont.aestronglyMeasurable hH hH_meas hbound_int hJH_meas

/-! ### standard Lean axioms Non-Vacuity Witnesses -/

/-- **Under standard Lean axioms, constant-integrand Fubini witness**: on any finite measure space
`(α, ν)`,
applying stochastic Fubini to a constant predictable integrand `fun _ ↦ H₀` yields both
predictability and almost-sure agreement with `ν.real univ • J H₀`. -/
theorem IsLineWalshIntegralFor.stochastic_fubini_const
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H₀ : ℝ × ℝ → Ω → ℝ} (hH₀ : IsLinePredictableWalshIntegrand μ ℱ T H₀) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ∫ _ : α, H₀ z ω ∂ν) ∧
      (fun ω ↦ ∫ _ : α, J H₀ ω ∂ν) =ᵐ[μ] J (fun z ω ↦ ∫ _ : α, H₀ z ω ∂ν) ∧
      J (fun z ω ↦ ∫ _ : α, H₀ z ω ∂ν) =ᵐ[μ] ν.real univ • J H₀ := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let H : α → ℝ × ℝ → Ω → ℝ := fun _ ↦ H₀
  have hH_meas : AEStronglyMeasurable (fun q : α × ((ℝ × ℝ) × Ω) ↦ H q.1 q.2.1 q.2.2)
      (ν.prod (posHalfLineSpaceTimeMeasure.prod μ)) :=
    hH₀.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hH_int : Integrable (fun _ : α ↦
      Real.sqrt (∫ q, H₀ q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) ν :=
    integrable_const _
  have hJH_meas : AEStronglyMeasurable (fun q : α × Ω ↦ J H₀ q.2) (ν.prod μ) :=
    (hJ.isometry H₀ hH₀).1.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  obtain ⟨hpred, hfub⟩ := IsLineWalshIntegralFor.stochastic_fubini_finiteMeasure hJ
    (fun _ ↦ hH₀) hH_meas hH_int hJH_meas
  have heq : (fun z ω ↦ ∫ _ : α, H₀ z ω ∂ν) = ν.real univ • H₀ := by
    ext z ω; simp [integral_const, smul_eq_mul]
  refine ⟨hpred, hfub, ?_⟩
  rw [heq]
  exact hJ.map_smul (ν.real univ) H₀ hH₀

/-- **Under standard Lean axioms, two-point discrete Fubini witness**: on `Fin 2` equipped with
the counting
measure `Measure.dirac 0 + Measure.dirac 1`, stochastic Fubini recovers exact additivity
`J (H₀ + H₁) =ᵐ[μ] J H₀ + J H₁` for any predictable Walsh integrands `H₀, H₁`. -/
theorem IsLineWalshIntegralFor.stochastic_fubini_twoPoint
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H₀ H₁ : ℝ × ℝ → Ω → ℝ}
    (hH₀ : IsLinePredictableWalshIntegrand μ ℱ T H₀)
    (hH₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁) :
    let ν : Measure (Fin 2) := Measure.dirac 0 + Measure.dirac 1
    let H : Fin 2 → ℝ × ℝ → Ω → ℝ := fun i ↦ if i = 0 then H₀ else H₁
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ∫ i, H i z ω ∂ν) ∧
      (fun ω ↦ ∫ i, J (H i) ω ∂ν) =ᵐ[μ] J (fun z ω ↦ ∫ i, H i z ω ∂ν) ∧
      J (H₀ + H₁) =ᵐ[μ] J H₀ + J H₁ := by
  intro ν H
  have hH : ∀ i : Fin 2, IsLinePredictableWalshIntegrand μ ℱ T (H i) := fun i ↦ by
    fin_cases i <;> [exact hH₀; exact hH₁]
  have hH_int : Integrable (fun i : Fin 2 ↦
      Real.sqrt (∫ q, H i q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) ν :=
    Integrable.of_finite
  obtain ⟨hpred, hfub⟩ := IsLineWalshIntegralFor.stochastic_fubini_countable hJ hH hH_int
  have hsum_H : (fun z ω ↦ ∫ i, H i z ω ∂ν) = H₀ + H₁ := by
    ext z ω
    change ∫ i : Fin 2, H i z ω ∂(Measure.dirac 0 + Measure.dirac 1) = H₀ z ω + H₁ z ω
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_dirac, integral_dirac]
    simp [H]
  have hsum_J : (fun ω ↦ ∫ i, J (H i) ω ∂ν) = J H₀ + J H₁ := by
    ext ω
    change ∫ i : Fin 2, J (H i) ω ∂(Measure.dirac 0 + Measure.dirac 1) = J H₀ ω + J H₁ ω
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_dirac, integral_dirac]
    simp [H]
  refine ⟨hpred, hfub, ?_⟩
  rw [← hsum_H, ← hsum_J]
  exact hfub.symm

end StochasticFubini

end ProbabilityTheory.SheCore
