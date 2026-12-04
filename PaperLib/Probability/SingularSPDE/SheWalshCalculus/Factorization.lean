/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Calculus

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Whole-Line Walsh Factorization and Indicator Pull-Out

Factorization and $\mathcal{F}_s$-measurable indicator pull-out calculus for any whole-line Walsh
stochastic integral `IsLineWalshIntegralFor μ ℱ T W J`:

* `IsLineWalshIntegralFor.rect_eq_memLp_two`: action on $L^2(\mu)$-integrable
  $\mathcal{F}_a$-measurable elementary predictable rectangles.
* `IsLineWalshIntegralFor.pull_out_factor`: factorization $J(\psi \cdot Y) = Y \cdot W(\psi)$
  for $\mathcal{F}_a$-measurable $Y \in L^2(\mu)$ and $\psi \in L^2((a, T] \times \mathbb{R})$.
* `IsLineWalshIntegralFor.mul_indicator_mem_predictable` and
  `IsLineWalshIntegralFor.mul_indicator_ae_eq`: predictability and pull-out
  $J(\mathbf{1}_A \cdot H) = \mathbf{1}_A \cdot J(H)$ for $A \in \mathcal{F}_s$ and $H$
  supported in $\{r > s\}$.

## Main declarations

* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.rect_eq_memLp_two`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.pull_out_factor`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.mul_indicator_mem_predictable`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.mul_indicator_ae_eq`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.SheCore

section FactorizationHelpers

private lemma toLp_eq_of_memLp_eq' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hfg : f =ᵐ[ν] g) :
    hf.toLp f = hg.toLp g :=
  Lp.ext (hf.coeFn_toLp.trans (hfg.trans hg.coeFn_toLp.symm))

private lemma norm_sq_toLp_eq_integral_sq' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ by simp [hx, sq])

private lemma norm_sq_Lp_eq_integral_sq' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℝ 2 ν) : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂ν := by
  simpa only [Lp.toLp_coeFn] using norm_sq_toLp_eq_integral_sq' (Lp.memLp u)

private noncomputable def clampNat' (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private lemma abs_clampNat_le' (n : ℕ) (x : ℝ) : |clampNat' n x| ≤ |x| := by
  dsimp only [clampNat']; rcases le_total x (n : ℝ) with h1 | h1
  · rw [min_eq_right h1]; rcases le_total (-(n : ℝ)) x with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
        abs_of_nonpos (h2.trans (by linarith))]; linarith
  · rw [min_eq_left h1, max_eq_right (by linarith : -(n : ℝ) ≤ (n : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by linarith)]; exact h1

private lemma abs_clampNat_le_nat' (n : ℕ) (x : ℝ) : |clampNat' n x| ≤ (n : ℝ) :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampNat_eventually_eq' (x : ℝ) : ∃ N : ℕ, ∀ n ≥ N, clampNat' n x = x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|; refine ⟨N, fun n hn ↦ ?_⟩
  have hle : |x| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
  rw [abs_le] at hle; simp [clampNat', min_eq_right hle.2, max_eq_right hle.1]

private lemma clampNat_memLp_top' {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {a : ℝ} (n : ℕ) {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) :
    MemLp (fun ω ↦ clampNat' n (Y ω)) ⊤ μ :=
  memLp_top_of_bound
    (((measurable_const.max (measurable_const.min hYm)).mono (ℱ.le a) le_rfl).aestronglyMeasurable)
    (n : ℝ) (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_clampNat_le_nat' n (Y ω))

private lemma memLp_two_prod_mul' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → ℝ} {g : β → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β ↦ f p.1 * g p.2) 2 (μ.prod ν) :=
  (memLp_two_iff_integrable_sq
    ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd))).mpr
    ((hf.integrable_sq.mul_prod hg.integrable_sq).congr (.of_forall fun _ ↦ (mul_pow _ _ 2).symm))

private noncomputable def indicatorCLM' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Set α) (hS : MeasurableSet S) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp (S.indicator u)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (u + v)).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp v).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp u).indicator hS.nullMeasurableSet).toLp _)
            (((Lp.memLp v).indicator hS.nullMeasurableSet).toLp _),
          Lp.coeFn_add u v] with q h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        by_cases hq : q ∈ S
        · have h5' : (u + v : Lp ℝ 2 ν) q = u q + v q := h5
          simp only [Set.indicator_of_mem hq]; exact h5'
        · simp [hq]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (c • u)).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp u).indicator hS.nullMeasurableSet).toLp _),
          Lp.coeFn_smul c u] with q h1 h2 h3 h4
        simp only [RingHom.id_apply]; rw [h1, h3, Pi.smul_apply, h2]
        by_cases hq : q ∈ S
        · have h4' : (c • u : Lp ℝ 2 ν) q = c • u q := h4
          simp only [Set.indicator_of_mem hq]; exact h4'
        · simp [hq] } 1 fun u ↦ by
    rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top ?_
    rw [eLpNorm_congr_ae ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp]
    exact eLpNorm_mono_ae ((Lp.aestronglyMeasurable u).indicator hS) (.of_forall fun q ↦ by
      by_cases hq : q ∈ S <;> simp [hq])

private lemma indicatorCLM_coeFn' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Set α) (hS : MeasurableSet S) (u : Lp ℝ 2 ν) :
    (indicatorCLM' S hS u : α → ℝ) =ᵐ[ν] S.indicator u :=
  ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp

private lemma indicatorCLM_toLp_ae' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Set α) (hS : MeasurableSet S) {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hae : S.indicator f =ᵐ[ν] g) : indicatorCLM' S hS (hf.toLp f) = hg.toLp g := Lp.ext <| by
  filter_upwards [indicatorCLM_coeFn' S hS (hf.toLp f), hf.coeFn_toLp,
    hg.coeFn_toLp, hae] with q h1 h2 h3 h4
  rw [h1, h3, ← h4]; by_cases hq : q ∈ S <;> simp [hq, h2]

private lemma isClosed_ae_zero_on' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Set α) (hS : MeasurableSet S) :
    IsClosed {u : Lp ℝ 2 ν | ∀ᵐ q ∂ν, q ∈ S → (u : α → ℝ) q = 0} := by
  have heq : {u : Lp ℝ 2 ν | ∀ᵐ q ∂ν, q ∈ S → (u : α → ℝ) q = 0} =
      indicatorCLM' S hS ⁻¹' {0} := by
    ext u; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Lp.ext_iff]
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · filter_upwards [indicatorCLM_coeFn' S hS u, Lp.coeFn_zero ℝ 2 ν, hu] with q h1 h2 h3
      rw [h1, h2, Pi.zero_apply]; by_cases hq : q ∈ S <;> simp [hq, h3]
    · filter_upwards [indicatorCLM_coeFn' S hS u, Lp.coeFn_zero ℝ 2 ν, hu] with q h1 h2 h3 hq
      rw [← Set.indicator_of_mem hq (u : α → ℝ), ← h1, h3, h2, Pi.zero_apply]
  rw [heq]; exact isClosed_singleton.preimage (indicatorCLM' S hS).continuous

private lemma forAll_span_closure' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (G : Set E) (hS : S = (Submodule.span ℝ G).topologicalClosure)
    {P : S → Prop} (hP_cl : IsClosed {u : S | P u})
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v)) (hsmul : ∀ (c : ℝ) u, P u → P (c • u))
    (hG : ∀ x (hx : x ∈ G),
      P ⟨x, hS ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span hx)⟩) :
    ∀ u : S, P u := by
  have hS_cl : IsClosed (S : Set E) := hS ▸ Submodule.isClosed_topologicalClosure _
  let W : Submodule ℝ E :=
    { carrier := {x | ∃ hx : x ∈ S, P ⟨x, hx⟩}
      zero_mem' := ⟨S.zero_mem, h0⟩
      add_mem' := fun ⟨hx, hPx⟩ ⟨hy, hPy⟩ ↦ ⟨S.add_mem hx hy, hadd ⟨_, hx⟩ ⟨_, hy⟩ hPx hPy⟩
      smul_mem' := fun c {x} ⟨hx, hPx⟩ ↦ ⟨S.smul_mem c hx, hsmul c ⟨_, hx⟩ hPx⟩ }
  have hW_cl : IsClosed (W : Set E) := by
    have heq : (W : Set E) = Subtype.val '' {u : S | P u} := by
      ext v; exact ⟨fun ⟨hv, hPv⟩ ↦ ⟨⟨v, hv⟩, hPv, rfl⟩,
        fun ⟨⟨w, hw⟩, hPw, hwe⟩ ↦ by subst hwe; exact ⟨hw, hPw⟩⟩
    rw [heq]; exact hS_cl.isClosedEmbedding_subtypeVal.isClosedMap _ hP_cl
  have hle : S ≤ W := by
    rw [hS]; refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun x hx ↦ ?_) hW_cl
    exact ⟨hS ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span hx), hG x hx⟩
  exact fun u ↦ (hle u.2).2

private noncomputable def lineRectKernel' (a b : ℝ) (φ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0

private lemma memLp_lineRectKernel' (a b : ℝ) {φ : ℝ → ℝ} (hφ : MemLp φ 2 (volume : Measure ℝ)) :
    MemLp (lineRectKernel' a b φ) 2 posHalfLineSpaceTimeMeasure := by
  have hind : MemLp ((Ioc a b).indicator fun _ : ℝ ↦ (1 : ℝ)) 2
      ((volume : Measure ℝ).restrict (Ioi 0)) :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
      (Or.inr (Measure.restrict_apply_le _ _ |>.trans_lt
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne)
  have hprod : MemLp (fun z : ℝ × ℝ ↦
      (Ioc a b).indicator (fun _ : ℝ ↦ (1 : ℝ)) z.1 * φ z.2) 2 posHalfLineSpaceTimeMeasure := by
    rw [posHalfLineSpaceTimeMeasure_def]; exact memLp_two_prod_mul' hind hφ
  exact hprod.ae_eq (.of_forall fun z ↦ by
    by_cases hz : a < z.1 ∧ z.1 ≤ b <;> simp [lineRectKernel', hz, Set.mem_Ioc])

private lemma memLp_lineRectProd' (a b : ℝ) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume : Measure ℝ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    MemLp (fun p : (ℝ × ℝ) × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2
      (posHalfLineSpaceTimeMeasure.prod P) :=
  (memLp_two_prod_mul' (memLp_lineRectKernel' a b hφ) hY).ae_eq (.of_forall fun p ↦ by
    by_cases hp : a < p.1.1 ∧ p.1.1 ≤ b <;> simp [lineRectKernel', hp])

private lemma clamp_diff_sq_tendsto' {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {ν : Measure (α × Ω)} {K : α → ℝ} {Y : Ω → ℝ}
    (hH : MemLp (fun p : α × Ω ↦ K p.1 * Y p.2) 2 ν)
    (hHn : ∀ n : ℕ, MemLp (fun p : α × Ω ↦ K p.1 * clampNat' n (Y p.2)) 2 ν) :
    Tendsto (fun n : ℕ ↦ ∫ p : α × Ω,
      (K p.1 * clampNat' n (Y p.2) - K p.1 * Y p.2) ^ 2 ∂ν) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) (p : α × Ω) ↦ (K p.1 * clampNat' n (Y p.2) - K p.1 * Y p.2) ^ 2)
    (f := fun _ : α × Ω ↦ (0 : ℝ)) (fun p : α × Ω ↦ 4 * (K p.1 * Y p.2) ^ 2)
    (fun n ↦ ((hHn n).sub hH).integrable_sq.aestronglyMeasurable) (hH.integrable_sq.const_mul 4)
    (fun n ↦ .of_forall fun p : α × Ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : |K p.1 * clampNat' n (Y p.2)| ≤ |K p.1 * Y p.2| := by
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (abs_clampNat_le' n _) (abs_nonneg _)
      have hab : |K p.1 * clampNat' n (Y p.2) - K p.1 * Y p.2| ≤ 2 * |K p.1 * Y p.2| :=
        (abs_sub _ _).trans (by linarith)
      nlinarith [sq_abs (K p.1 * clampNat' n (Y p.2) - K p.1 * Y p.2), sq_abs (K p.1 * Y p.2),
        abs_nonneg (K p.1 * clampNat' n (Y p.2) - K p.1 * Y p.2), abs_nonneg (K p.1 * Y p.2)])
    (.of_forall fun p : α × Ω ↦ by
      obtain ⟨N, hN⟩ := clampNat_eventually_eq' (Y p.2)
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by simp [hN n hn]⟩))

private lemma isLinePredictableWalshIntegrand_curry' {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} (u : lineWalshPredictableSubspace μ ℱ T) :
    IsLinePredictableWalshIntegrand μ ℱ T (Function.curry (u.1 : _ → ℝ)) := by
  have hmem : MemLp (Function.uncurry (Function.curry (u.1 : _ → ℝ))) 2
      (posHalfLineSpaceTimeMeasure.prod μ) := Lp.memLp u.1
  refine ⟨hmem, ?_⟩
  have hto : hmem.toLp (Function.uncurry (Function.curry (u.1 : _ → ℝ))) = u.1 :=
    (toLp_eq_of_memLp_eq' hmem (Lp.memLp u.1) EventuallyEq.rfl).trans (Lp.toLp_coeFn u.1 _)
  rw [hto]; exact u.2

private lemma closed_on_lineWalshPredictableSubspace' {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {P : lineWalshPredictableSubspace μ ℱ T → Prop}
    (hP_closed : IsClosed {u : lineWalshPredictableSubspace μ ℱ T | P u})
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v)) (hsmul : ∀ (c : ℝ) u, P u → P (c • u))
    (hdet : ∀ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
      (hlp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (posHalfLineSpaceTimeMeasure.prod μ))
      (_ : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0)
      (hm : hlp.toLp _ ∈ lineWalshPredictableSubspace μ ℱ T), P ⟨hlp.toLp _, hm⟩)
    (hrect : ∀ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
      (hlp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
        if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2
        (posHalfLineSpaceTimeMeasure.prod μ)),
      0 ≤ a → a ≤ b → b ≤ T → MemLp φ 2 (volume : Measure ℝ) → Measurable[ℱ a] Y →
      MemLp Y ⊤ μ → ∀ (hm : hlp.toLp _ ∈ lineWalshPredictableSubspace μ ℱ T),
      P ⟨hlp.toLp _, hm⟩) :
    ∀ u : lineWalshPredictableSubspace μ ℱ T, P u :=
  forAll_span_closure' (lineWalshPredictableSubspace μ ℱ T) _
    (lineWalshPredictableSubspace_def μ ℱ T) hP_closed h0 hadd hsmul fun _ hx ↦ by
      rcases hx with ⟨ψ, hψ, hlp, hsupp, rfl⟩ | ⟨a, b, φ, Y, hlp, ha, hab, hbT, hφ, hYm, hYb, rfl⟩
      · exact hdet ψ hψ hlp hsupp _
      · exact hrect a b φ Y hlp ha hab hbT hφ hYm hYb _

end FactorizationHelpers

section FactorizationAndIndicator

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma ae_eq_mul_of_clamp_approx {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    {Y : Ω → ℝ} (hY2 : MemLp Y 2 μ)
    (hYn_b : ∀ n : ℕ, MemLp (fun ω ↦ clampNat' n (Y ω)) ⊤ μ)
    (hpred : IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ψ z * Y ω))
    (hpred_n : ∀ n : ℕ, IsLinePredictableWalshIntegrand μ ℱ T
      (fun z ω ↦ ψ z * clampNat' n (Y ω)))
    (heq_n : ∀ n : ℕ, J (fun z ω ↦ ψ z * clampNat' n (Y ω)) =ᵐ[μ]
      fun ω ↦ clampNat' n (Y ω) * W ψ ω) :
    J (fun z ω ↦ ψ z * Y ω) =ᵐ[μ] fun ω ↦ Y ω * W ψ ω := by
  let Yn : ℕ → Ω → ℝ := fun n ω ↦ clampNat' n (Y ω)
  let H : ℝ × ℝ → Ω → ℝ := fun z ω ↦ ψ z * Y ω
  let Hn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z ω ↦ ψ z * Yn n ω
  have hdiff_tend : Tendsto (fun n ↦ ∫ ω, (J H ω - Yn n ω * W ψ ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    have heq_int : ∀ n, ∫ ω, (J H ω - Yn n ω * W ψ ω) ^ 2 ∂μ =
        ∫ p, (Hn n p.1 p.2 - H p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := fun n ↦ by
      have hae : (fun ω ↦ (J H ω - Yn n ω * W ψ ω) ^ 2) =ᵐ[μ] fun ω ↦ (J (H - Hn n) ω) ^ 2 := by
        filter_upwards [IsLineWalshIntegralFor.map_sub hJ hpred (hpred_n n), heq_n n]
          with ω hsub hrect
        rw [hsub, Pi.sub_apply, hrect]
      rw [integral_congr_ae hae,
        (hJ.isometry (H - Hn n) (isLinePredictableWalshIntegrand_sub hpred (hpred_n n))).2.2]
      exact integral_congr_ae (.of_forall fun p ↦ by dsimp [H, Hn]; ring)
    simp_rw [heq_int]
    exact clamp_diff_sq_tendsto' (memLp_two_prod_mul' hψ hY2)
      (fun n ↦ memLp_two_prod_mul' hψ ((hYn_b n).mono_exponent le_top))
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((J H ω - Y ω * W ψ ω) ^ 2) ∂μ ≤ 0 := by
    have hpw : ∀ ω, Tendsto (fun n ↦ ENNReal.ofReal ((J H ω - Yn n ω * W ψ ω) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((J H ω - Y ω * W ψ ω) ^ 2))) := fun ω ↦ by
      obtain ⟨N, hN⟩ := clampNat_eventually_eq' (Y ω)
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by simp [Yn, hN n hn]⟩)
    calc ∫⁻ ω, ENNReal.ofReal ((J H ω - Y ω * W ψ ω) ^ 2) ∂μ
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal ((J H ω - Yn n ω * W ψ ω) ^ 2)) atTop ∂μ := by
          simp_rw [← fun ω ↦ (hpw ω).liminf_eq.symm]
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((J H ω - Yn n ω * W ψ ω) ^ 2) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦
            ((((hJ.isometry H hpred).1.aestronglyMeasurable.sub
              ((hYn_b n).fun_mul (hJ.whiteNoise.memLp_two ψ) :
                MemLp _ 2 μ).aestronglyMeasurable).pow 2).aemeasurable.ennreal_ofReal)
      _ = 0 := by
          have hconv : ∀ n, ∫⁻ ω, ENNReal.ofReal ((J H ω - Yn n ω * W ψ ω) ^ 2) ∂μ =
              ENNReal.ofReal (∫ ω, (J H ω - Yn n ω * W ψ ω) ^ 2 ∂μ) := fun n ↦
            (ofReal_integral_eq_lintegral_ofReal (((hJ.isometry H hpred).1.sub
              ((hYn_b n).fun_mul (hJ.whiteNoise.memLp_two ψ))).integrable_sq)
              (.of_forall fun _ ↦ sq_nonneg _)).symm
          simp_rw [hconv]
          simpa [Function.comp_def] using
            ((ENNReal.continuous_ofReal.tendsto 0).comp hdiff_tend).liminf_eq
  have hae_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal ((J H ω - Y ω * W ψ ω) ^ 2)) μ :=
    (((hJ.isometry H hpred).1.aestronglyMeasurable.sub
      (hY2.aestronglyMeasurable.mul
        (hJ.whiteNoise.memLp_two ψ).aestronglyMeasurable)).pow 2).aemeasurable.ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff' hae_meas).mp (nonpos_iff_eq_zero.mp hfatou)] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (sq_nonneg _)))

/-- Action of any whole-line Walsh integral on an elementary predictable rectangle with an
$L^2(\mu)$-integrable $\mathcal{F}_a$-measurable coefficient. -/
theorem IsLineWalshIntegralFor.rect_eq_memLp_two {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {φ : ℝ → ℝ} (hφ : MemLp φ 2 (volume : Measure ℝ))
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) (hY2 : MemLp Y 2 μ) :
    J (fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y ω else 0) =ᵐ[μ]
      fun ω ↦ Y ω * W (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) ω := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hcongr_rect : ∀ Z : Ω → ℝ,
      Function.uncurry (fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Z ω else 0) =
      Function.uncurry (fun z ω ↦ lineRectKernel' a b φ z * Z ω) := fun Z ↦ by
    ext ⟨z, ω⟩; by_cases hz : a < z.1 ∧ z.1 ≤ b <;> simp [lineRectKernel', hz]
  have hpred := isLinePredictableWalshIntegrand_congr_ae
    (isLinePredictableWalshIntegrand_rect_memLp_two ha hab hbT hφ hYm hY2)
    (.of_forall (congrFun (hcongr_rect Y)))
  have hpred_n : ∀ n : ℕ, IsLinePredictableWalshIntegrand μ ℱ T
      (fun z ω ↦ lineRectKernel' a b φ z * clampNat' n (Y ω)) := fun n ↦
    isLinePredictableWalshIntegrand_congr_ae
      (isLinePredictableWalshIntegrand_rect_memLp_two ha hab hbT hφ
        (measurable_const.max (measurable_const.min hYm))
        ((clampNat_memLp_top' n hYm).mono_exponent le_top))
      (.of_forall (congrFun (hcongr_rect _)))
  have heq_n : ∀ n : ℕ,
      J (fun z ω ↦ lineRectKernel' a b φ z * clampNat' n (Y ω)) =ᵐ[μ]
      fun ω ↦ clampNat' n (Y ω) * W (lineRectKernel' a b φ) ω := fun n ↦
    (IsLineWalshIntegralFor.congr_ae hJ (hpred_n n)
      (.of_forall (congrFun (hcongr_rect _).symm))).trans
      (hJ.rect_eq a b ha hab hbT φ hφ _ (measurable_const.max (measurable_const.min hYm))
        (clampNat_memLp_top' n hYm))
  exact (IsLineWalshIntegralFor.congr_ae hJ
    (isLinePredictableWalshIntegrand_rect_memLp_two ha hab hbT hφ hYm hY2)
    (.of_forall (congrFun (hcongr_rect Y)))).trans
    (ae_eq_mul_of_clamp_approx hJ (memLp_lineRectKernel' a b hφ) hY2
      (fun n ↦ clampNat_memLp_top' n hYm) hpred hpred_n heq_n)

private noncomputable def rectSpanSub (a T : ℝ) :
    Submodule ℝ (Lp ℝ 2 posHalfLineSpaceTimeMeasure) :=
  (Submodule.span ℝ {u : Lp ℝ 2 posHalfLineSpaceTimeMeasure |
    ∃ (a' b' : ℝ) (φ : ℝ → ℝ) (hφ : MemLp φ 2 (volume : Measure ℝ)),
      a ≤ a' ∧ a' ≤ b' ∧ b' ≤ T ∧
      u = (memLp_lineRectKernel' a' b' hφ).toLp (lineRectKernel' a' b' φ)}).topologicalClosure

private lemma mem_rectSpanSub_of_supp_Ioc {a T : ℝ}
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc a T → ψ z = 0) :
    hψ.toLp ψ ∈ rectSpanSub a T := by
  let K := rectSpanSub a T
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let u₀ := hψ.toLp ψ
  let r : Lp ℝ 2 posHalfLineSpaceTimeMeasure := u₀ - K.starProjection u₀
  let Sout : Set (ℝ × ℝ) := {z | z.1 ≤ a ∨ T < z.1}
  have hSout : MeasurableSet Sout :=
    (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_lt measurable_const measurable_fst)
  have hr_supp : ∀ᵐ z ∂posHalfLineSpaceTimeMeasure, z ∈ Sout → (r : ℝ × ℝ → ℝ) z = 0 := by
    have hK_supp :
        ∀ v : K, ∀ᵐ z ∂posHalfLineSpaceTimeMeasure, z ∈ Sout → (v.1 : ℝ × ℝ → ℝ) z = 0 :=
      forAll_span_closure' K _ rfl
        ((isClosed_ae_zero_on' Sout hSout).preimage continuous_subtype_val)
        (by filter_upwards [Lp.coeFn_zero ℝ 2 _] with z hz _; simpa using hz)
        (fun v₁ v₂ h1 h2 ↦ by
          filter_upwards [Lp.coeFn_add v₁.1 v₂.1, h1, h2] with z hadd hv1 hv2 hmem
          rw [show ((v₁ + v₂).1 : _ → ℝ) z = (v₁.1 : _ → ℝ) z + (v₂.1 : _ → ℝ) z from hadd,
            hv1 hmem, hv2 hmem, add_zero])
        (fun c v hv ↦ by
          filter_upwards [Lp.coeFn_smul c v.1, hv] with z hsm hvz hmem
          rw [show ((c • v).1 : _ → ℝ) z = c • (v.1 : _ → ℝ) z from hsm, hvz hmem, smul_zero])
        (fun _ hx ↦ by
          rcases hx with ⟨a', b', φ, hφ, ha', hab', hb', rfl⟩
          filter_upwards [(memLp_lineRectKernel' a' b' hφ).coeFn_toLp] with z hz hmem
          rw [hz]; by_cases h : a' < z.1 ∧ z.1 ≤ b'
          · exact False.elim (by rcases hmem with hle | hgt <;> linarith [h.1, h.2])
          · simp [lineRectKernel', h])
    filter_upwards [hψ.coeFn_toLp, Lp.coeFn_sub u₀ (K.starProjection u₀),
      hK_supp ⟨K.starProjection u₀, Submodule.starProjection_apply_mem K u₀⟩] with z h1 h2 h3 hmem
    have hnot : z.1 ∉ Ioc a T := fun hm ↦ by rcases hmem with hle | hgt <;> linarith [hm.1, hm.2]
    rw [h2, Pi.sub_apply, h1, hsupp z hnot, h3 hmem, sub_zero]
  have hr_box_sub : ∀ (a' b' c d : ℝ), a ≤ a' → a' ≤ b' → b' ≤ T → c ≤ d →
      ∫ z in Ioc a' b' ×ˢ Ioc c d, (r : ℝ × ℝ → ℝ) z ∂posHalfLineSpaceTimeMeasure = 0 := by
    intro a' b' c d ha' hab' hb' _
    let φ : ℝ → ℝ := (Ioc c d).indicator fun _ ↦ (1 : ℝ)
    have hφ : MemLp φ 2 (volume : Measure ℝ) := memLp_indicator_const 2
      measurableSet_Ioc.nullMeasurableSet 1
      (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    let w := (memLp_lineRectKernel' a' b' hφ).toLp (lineRectKernel' a' b' φ)
    have hw_mem : w ∈ K := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨a', b', φ, hφ, ha', hab', hb', rfl⟩)
    have hinner : inner ℝ w r = 0 := Submodule.inner_right_of_mem_orthogonal hw_mem
      (Submodule.sub_starProjection_mem_orthogonal u₀)
    rw [L2.inner_def] at hinner
    have hae : (fun z : ℝ × ℝ ↦ inner ℝ (w z) (r z)) =ᵐ[posHalfLineSpaceTimeMeasure]
        (Ioc a' b' ×ˢ Ioc c d).indicator (r : ℝ × ℝ → ℝ) := by
      filter_upwards [(memLp_lineRectKernel' a' b' hφ).coeFn_toLp] with z hz
      rw [RCLike.inner_apply, conj_trivial, hz]
      by_cases hz1 : a' < z.1 ∧ z.1 ≤ b' <;> by_cases hz2 : c < z.2 ∧ z.2 ≤ d <;>
        simp [lineRectKernel', φ, Set.indicator, mem_prod, mem_Ioc, hz1, hz2]
    rwa [integral_congr_ae hae, integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
      at hinner
  let C_Ioc : Set (Set ℝ) := {t | ∃ c d : ℝ, t = Ioc c d}
  let P_sys : Set (Set (ℝ × ℝ)) := Set.image2 (· ×ˢ ·) C_Ioc C_Ioc
  have hgen : Prod.instMeasurableSpace = MeasurableSpace.generateFrom P_sys := by
    have hR : MeasurableSpace.generateFrom C_Ioc = Real.measurableSpace := by
      rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioc ℝ]
      refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_mono ?_)
      · rintro _ ⟨c, d, rfl⟩; by_cases hlt : c < d
        · exact MeasurableSpace.measurableSet_generateFrom ⟨c, d, hlt, rfl⟩
        · rw [Ioc_eq_empty hlt]; exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
      · rintro _ ⟨c, d, _, rfl⟩; exact ⟨c, d, rfl⟩
    have hcov : IsCountablySpanning C_Ioc := by
      refine ⟨fun n : ℕ ↦ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1), fun _ ↦ ⟨_, _, rfl⟩, ?_⟩
      ext x; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|; rw [abs_lt] at hn; exact ⟨n, by linarith, by linarith⟩
    exact (generateFrom_eq_prod hR hR hcov hcov).symm
  have hpi : IsPiSystem P_sys := by
    rintro _ ⟨_, ⟨a₁, b₁, rfl⟩, _, ⟨c₁, d₁, rfl⟩, rfl⟩
      _ ⟨_, ⟨a₂, b₂, rfl⟩, _, ⟨c₂, d₂, rfl⟩, rfl⟩ _
    exact ⟨_, ⟨max a₁ a₂, min b₁ b₂, rfl⟩, _, ⟨max c₁ c₂, min d₁ d₂, rfl⟩,
      by rw [prod_inter_prod, Ioc_inter_Ioc, Ioc_inter_Ioc]⟩
  have hcover : IsCountablySpanning P_sys := by
    refine ⟨fun n : ℕ ↦ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1) ×ˢ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1),
      fun _ ↦ ⟨_, ⟨_, _, rfl⟩, _, ⟨_, _, rfl⟩, rfl⟩, ?_⟩
    ext ⟨x, y⟩; simp only [mem_iUnion, mem_prod, mem_Ioc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (max |x| |y|)
    have hx : |x| < n := (le_max_left _ _).trans_lt hn
    have hy : |y| < n := (le_max_right _ _).trans_lt hn
    rw [abs_lt] at hx hy; exact ⟨n, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hr_int_P : ∀ s ∈ P_sys, IntegrableOn (r : ℝ × ℝ → ℝ) s posHalfLineSpaceTimeMeasure := by
    rintro _ ⟨_, ⟨a₁, b₁, rfl⟩, _, ⟨c, d, rfl⟩, rfl⟩
    refine integrableOn_Lp_of_measure_ne_top r (by norm_num) ?_
    rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod]
    exact ENNReal.mul_ne_top ((Measure.restrict_apply_le _ _).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hr_zero_P : ∀ s ∈ P_sys, ∫ z in s, (r : ℝ × ℝ → ℝ) z ∂posHalfLineSpaceTimeMeasure = 0 := by
    rintro _ ⟨_, ⟨a₁, b₁, rfl⟩, _, ⟨c, d, rfl⟩, rfl⟩
    have hae_ind :
        (Ioc a₁ b₁ ×ˢ Ioc c d).indicator (r : ℝ × ℝ → ℝ) =ᵐ[posHalfLineSpaceTimeMeasure]
        ((Ioc (max a₁ a) (min b₁ T)) ×ˢ Ioc c d).indicator (r : ℝ × ℝ → ℝ) := by
      filter_upwards [hr_supp] with z hz
      by_cases hzm : z.1 ∈ Ioc a T
      · simp only [Set.indicator, mem_prod, mem_Ioc]
        by_cases h1 : a₁ < z.1 ∧ z.1 ≤ b₁ <;> by_cases h2 : c < z.2 ∧ z.2 ≤ d <;>
          simp [h1, h2, hzm.1, hzm.2]
      · have hmemS : z ∈ Sout := by
          by_contra hns; simp only [Sout, mem_ofPred_eq, not_or, not_le, not_lt] at hns
          exact hzm ⟨hns.1, hns.2⟩
        have hnot2 : z ∉ Ioc (max a₁ a) (min b₁ T) ×ˢ Ioc c d := fun hm ↦
          hzm ⟨(le_max_right _ _).trans_lt hm.1.1, hm.1.2.trans (min_le_right _ _)⟩
        rw [Set.indicator_of_notMem hnot2]
        by_cases hm1 : z ∈ Ioc a₁ b₁ ×ˢ Ioc c d
        · rw [Set.indicator_of_mem hm1, hz hmemS]
        · exact Set.indicator_of_notMem hm1 _
    rw [← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
      integral_congr_ae hae_ind, integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
    by_cases hle1 : max a₁ a ≤ min b₁ T
    · by_cases hle2 : c ≤ d
      · exact hr_box_sub (max a₁ a) (min b₁ T) c d (le_max_right _ _) hle1 (min_le_right _ _) hle2
      · rw [Ioc_eq_empty (not_le.mp hle2).not_gt, prod_empty, setIntegral_empty]
    · rw [Ioc_eq_empty (not_le.mp hle1).not_gt, empty_prod, setIntegral_empty]
  obtain ⟨v_cov, hv_cov, hcov_u⟩ := hcover
  have hu_eq : u₀ = K.starProjection u₀ := sub_eq_zero.mp (Lp.ext
    ((TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem
      hgen hpi v_cov hv_cov hcov_u (fun n ↦ hr_int_P _ (hv_cov n)) hr_zero_P).trans
      (Lp.coeFn_zero ℝ 2 _).symm))
  change u₀ ∈ K; rw [hu_eq]; exact Submodule.starProjection_apply_mem K u₀

private noncomputable def tensorRightCLM {μ : Measure Ω} [SFinite μ]
    (Z : Ω → ℝ) (hZ : MemLp Z 2 μ) :
    Lp ℝ 2 posHalfLineSpaceTimeMeasure →L[ℝ] Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_two_prod_mul' (Lp.memLp u) hZ).toLp
        (fun p : (ℝ × ℝ) × Ω ↦ u p.1 * Z p.2)
      map_add' := fun u₁ u₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_two_prod_mul' (Lp.memLp (u₁ + u₂)) hZ).coeFn_toLp,
          Lp.coeFn_add ((memLp_two_prod_mul' (Lp.memLp u₁) hZ).toLp _)
            ((memLp_two_prod_mul' (Lp.memLp u₂) hZ).toLp _),
          (memLp_two_prod_mul' (Lp.memLp u₁) hZ).coeFn_toLp,
          (memLp_two_prod_mul' (Lp.memLp u₂) hZ).coeFn_toLp,
          Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u₁ u₂)] with p h0 hadd h1 h2 hp1
        rw [h0, hadd, Pi.add_apply, h1, h2,
          show (u₁ + u₂ : Lp ℝ 2 _) p.1 = u₁ p.1 + u₂ p.1 from hp1, add_mul]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_two_prod_mul' (Lp.memLp (c • u)) hZ).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_two_prod_mul' (Lp.memLp u) hZ).toLp _),
          (memLp_two_prod_mul' (Lp.memLp u) hZ).coeFn_toLp,
          Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c u)] with p h0 hsm h1 hp1
        simp only [RingHom.id_apply]; rw [h0, hsm, Pi.smul_apply, h1,
          show (c • u : Lp ℝ 2 _) p.1 = c * u p.1 from hp1, mul_assoc]; rfl }
    ‖hZ.toLp Z‖ fun u ↦ by
    rw [LinearMap.coe_mk, AddHom.coe_mk]
    have hsq : ‖(memLp_two_prod_mul' (Lp.memLp u) hZ).toLp
        (fun p : (ℝ × ℝ) × Ω ↦ u p.1 * Z p.2)‖ ^ 2 = (‖hZ.toLp Z‖ * ‖u‖) ^ 2 := by
      rw [norm_sq_toLp_eq_integral_sq', mul_pow, norm_sq_toLp_eq_integral_sq' hZ,
        norm_sq_Lp_eq_integral_sq' u]
      calc ∫ p : (ℝ × ℝ) × Ω, (u p.1 * Z p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)
          = ∫ p : (ℝ × ℝ) × Ω, (u p.1) ^ 2 * (Z p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) :=
            integral_congr_ae (.of_forall fun _ ↦ mul_pow _ _ 2)
        _ = (∫ z, (u z) ^ 2 ∂posHalfLineSpaceTimeMeasure) * ∫ ω, (Z ω) ^ 2 ∂μ :=
            integral_prod_mul (fun z ↦ (u z) ^ 2) (fun ω ↦ (Z ω) ^ 2)
        _ = (∫ ω, (Z ω) ^ 2 ∂μ) * ∫ z, (u z) ^ 2 ∂posHalfLineSpaceTimeMeasure := mul_comm _ _
    nlinarith [norm_nonneg ((memLp_two_prod_mul' (Lp.memLp u) hZ).toLp
      (fun p : (ℝ × ℝ) × Ω ↦ u p.1 * Z p.2)),
      mul_nonneg (norm_nonneg (hZ.toLp Z)) (norm_nonneg u)]

private lemma tensorRightCLM_toLp_ae {μ : Measure Ω} [SFinite μ] (Z : Ω → ℝ) (hZ : MemLp Z 2 μ)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 posHalfLineSpaceTimeMeasure)
    {h : (ℝ × ℝ) × Ω → ℝ} (hh : MemLp h 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (hae : (fun p : (ℝ × ℝ) × Ω ↦ f p.1 * Z p.2) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] h) :
    tensorRightCLM Z hZ (hf.toLp f) = hh.toLp h := Lp.ext <| by
  filter_upwards [(memLp_two_prod_mul' (Lp.memLp (hf.toLp f)) hZ).coeFn_toLp,
    Measure.quasiMeasurePreserving_fst.ae hf.coeFn_toLp, hh.coeFn_toLp, hae] with p h1 h2 h3 h4
  rw [show (tensorRightCLM Z hZ (hf.toLp f) : _ → ℝ) p = (hf.toLp f : _ → ℝ) p.1 * Z p.2 from h1,
    show (hf.toLp f : _ → ℝ) p.1 = f p.1 from h2, h3, h4]

private lemma rectSpanSub_le_comap_tensorRight {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T a : ℝ} (ha : 0 ≤ a) {Z : Ω → ℝ} (hZm : Measurable[ℱ a] Z)
    (hZ2 : MemLp Z 2 μ) :
    rectSpanSub a T ≤ (lineWalshPredictableSubspace μ ℱ T).comap
      (tensorRightCLM Z hZ2).toLinearMap := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage (tensorRightCLM Z hZ2).continuous)
  rintro _ ⟨a', b', φ, hφ, ha', hab', hb', rfl⟩
  have hpr := isLinePredictableWalshIntegrand_rect_memLp_two (ha.trans ha') hab' hb' hφ
    (hZm.mono (ℱ.mono ha') le_rfl) hZ2
  change tensorRightCLM Z hZ2 ((memLp_lineRectKernel' a' b' hφ).toLp (lineRectKernel' a' b' φ)) ∈
    lineWalshPredictableSubspace μ ℱ T
  rw [tensorRightCLM_toLp_ae Z hZ2 _ hpr.1 (.of_forall fun p ↦ by
    by_cases hp : a' < p.1.1 ∧ p.1.1 ≤ b' <;> simp [lineRectKernel', Function.uncurry, hp])]
  exact hpr.2

private noncomputable def mulBddCLM {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (g : α → ℝ) (hg : AEStronglyMeasurable g ν) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ x, ‖g x‖ ≤ C) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  have hmem : ∀ v : Lp ℝ 2 ν, MemLp (fun x ↦ g x * v x) 2 ν := fun v ↦
    (memLp_top_of_bound hg C (.of_forall hbdd)).fun_mul (Lp.memLp v)
  LinearMap.mkContinuous
    { toFun := fun v ↦ (hmem v).toLp (fun x ↦ g x * v x)
      map_add' := fun v₁ v₂ ↦ Lp.ext <| by
        filter_upwards [(hmem (v₁ + v₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem v₁).toLp _) ((hmem v₂).toLp _),
          (hmem v₁).coeFn_toLp, (hmem v₂).coeFn_toLp, Lp.coeFn_add v₁ v₂] with x h0 hadd h1 h2 hv
        rw [h0, hadd, Pi.add_apply, h1, h2, hv, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [(hmem (c • v)).coeFn_toLp, Lp.coeFn_smul c ((hmem v).toLp _),
          (hmem v).coeFn_toLp, Lp.coeFn_smul c v] with x h0 hsm h1 hv
        simp only [RingHom.id_apply]; rw [h0, hsm, Pi.smul_apply, h1, hv, Pi.smul_apply]
        dsimp; ring } C fun v ↦ by
    rw [LinearMap.coe_mk, AddHom.coe_mk]
    have hsq : ‖(hmem v).toLp (fun x ↦ g x * v x)‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
      rw [norm_sq_toLp_eq_integral_sq', mul_pow, norm_sq_Lp_eq_integral_sq' v, ← integral_const_mul]
      refine integral_mono (hmem v).integrable_sq ((Lp.memLp v).integrable_sq.const_mul (C ^ 2))
        fun x ↦ ?_
      have hg_sq : (g x) ^ 2 ≤ C ^ 2 := by
        have h1 : |g x| ≤ C := by simpa [Real.norm_eq_abs] using hbdd x
        nlinarith [sq_abs (g x), abs_nonneg (g x)]
      calc (g x * v x) ^ 2 = (g x) ^ 2 * (v x) ^ 2 := mul_pow _ _ 2
        _ ≤ C ^ 2 * (v x) ^ 2 := mul_le_mul_of_nonneg_right hg_sq (sq_nonneg _)
    nlinarith [norm_nonneg ((hmem v).toLp (fun x ↦ g x * v x)), mul_nonneg hC (norm_nonneg v)]

private lemma mulBddCLM_coeFn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (g : α → ℝ) (hg : AEStronglyMeasurable g ν) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ x, ‖g x‖ ≤ C) (v : Lp ℝ 2 ν) :
    (mulBddCLM g hg C hC hbdd v : α → ℝ) =ᵐ[ν] fun x ↦ g x * v x :=
  ((memLp_top_of_bound hg C (.of_forall hbdd)).fun_mul (Lp.memLp v)).coeFn_toLp

private lemma mulBddCLM_toLp_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (g : α → ℝ) (hg : AEStronglyMeasurable g ν) (C : ℝ) (hC : 0 ≤ C) (hbdd : ∀ x, ‖g x‖ ≤ C)
    {f h : α → ℝ} (hf : MemLp f 2 ν) (hh : MemLp h 2 ν) (hae : (fun x ↦ g x * f x) =ᵐ[ν] h) :
    mulBddCLM g hg C hC hbdd (hf.toLp f) = hh.toLp h := Lp.ext <| by
  filter_upwards [mulBddCLM_coeFn g hg C hC hbdd (hf.toLp f), hf.coeFn_toLp,
    hh.coeFn_toLp, hae] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

private lemma whiteNoise_congr_ae {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : MemLp φ₁ 2 posHalfLineSpaceTimeMeasure)
    (hae : φ₁ =ᵐ[posHalfLineSpaceTimeMeasure] φ₂) : W φ₁ =ᵐ[μ] W φ₂ := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have h₂ := h₁.ae_eq hae; have hdiff_lp := h₁.sub h₂
  have hsub : W (φ₁ - φ₂) =ᵐ[μ] W φ₁ - W φ₂ := by
    have h1 := hW.map_add (φ₁ - φ₂) φ₂ hdiff_lp h₂; rw [sub_add_cancel] at h1
    exact h1.mono fun _ hω ↦ eq_sub_of_add_eq hω.symm
  have hsq : ∫ ω, (W (φ₁ - φ₂) ω) ^ 2 ∂μ = 0 := by
    simpa only [sq] using (hW.integral_mul_eq _ _ hdiff_lp hdiff_lp).trans
      ((integral_congr_ae (hae.mono fun _ hz ↦ by simp [hz])).trans (integral_zero _ _))
  filter_upwards [hsub, (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (hW.memLp_two _).integrable_sq).mp hsq] with ω h1 h2
  exact sub_eq_zero.mp (h1.symm.trans (sq_eq_zero_iff.mp h2))

private noncomputable def whiteNoiseIsometry {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) :
    Lp ℝ 2 posHalfLineSpaceTimeMeasure →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun u := (hW.memLp_two u).toLp (W u)
  map_add' u v := Lp.ext <| by
    filter_upwards [(hW.memLp_two (u + v : Lp ℝ 2 _)).coeFn_toLp,
      Lp.coeFn_add ((hW.memLp_two u).toLp _) ((hW.memLp_two v).toLp _),
      (hW.memLp_two u).coeFn_toLp, (hW.memLp_two v).coeFn_toLp,
      whiteNoise_congr_ae hW (Lp.memLp (u + v)) (Lp.coeFn_add u v),
      hW.map_add u v (Lp.memLp u) (Lp.memLp v)] with ω h0 hadd hu hv hc hm
    rw [h0, hadd, Pi.add_apply, hu, hv, hc, hm, Pi.add_apply]
  map_smul' c u := Lp.ext <| by
    filter_upwards [(hW.memLp_two (c • u : Lp ℝ 2 _)).coeFn_toLp,
      Lp.coeFn_smul c ((hW.memLp_two u).toLp _), (hW.memLp_two u).coeFn_toLp,
      whiteNoise_congr_ae hW (Lp.memLp (c • u)) (Lp.coeFn_smul c u),
      hW.map_smul c u (Lp.memLp u)] with ω h0 hsm hu hc hm
    simp only [RingHom.id_apply]; rw [h0, hsm, Pi.smul_apply, hu, hc, hm, Pi.smul_apply]
  norm_map' u := by
    have hsq : ‖(hW.memLp_two u).toLp (W u)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_toLp_eq_integral_sq', norm_sq_Lp_eq_integral_sq' u]
      simpa only [sq] using hW.integral_mul_eq u u (Lp.memLp u) (Lp.memLp u)
    change ‖(hW.memLp_two u).toLp (W u)‖ = ‖u‖
    nlinarith [norm_nonneg ((hW.memLp_two u).toLp (W u)), norm_nonneg u]

private lemma whiteNoiseIsometry_toLp_ae {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {φ : ℝ × ℝ → ℝ}
    (hφ : MemLp φ 2 posHalfLineSpaceTimeMeasure) :
    (whiteNoiseIsometry hW (hφ.toLp φ) : Ω → ℝ) =ᵐ[μ] W φ :=
  (hW.memLp_two (hφ.toLp φ : Lp ℝ 2 _)).coeFn_toLp.trans
    (whiteNoise_congr_ae hW (Lp.memLp (hφ.toLp φ)) hφ.coeFn_toLp)

/-- **Factorization of $\mathcal{F}_a$-measurable factors**: for $0 \le a$, any deterministic
kernel $\psi \in L^2((0, \infty) \times \mathbb{R})$ vanishing outside $(a, T] \times \mathbb{R}$,
and any $\mathcal{F}_a$-measurable $Y \in L^2(\mu)$, the product
$(z, \omega) \mapsto \psi(z) Y(\omega)$ is a predictable Walsh integrand with Walsh integral
$Y \cdot W(\psi)$ almost surely. -/
theorem IsLineWalshIntegralFor.pull_out_factor {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T a : ℝ}
    (ha : 0 ≤ a) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc a T → ψ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) (hY2 : MemLp Y 2 μ) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ψ z * Y ω) ∧
      J (fun z ω ↦ ψ z * Y ω) =ᵐ[μ] fun ω ↦ Y ω * W ψ ω := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let K := rectSpanSub a T
  have hψ_mem : hψ.toLp ψ ∈ K := mem_rectSpanSub_of_supp_Ioc hψ hsupp
  have hpred_Z : ∀ {Z : Ω → ℝ}, Measurable[ℱ a] Z → MemLp Z 2 μ →
      IsLinePredictableWalshIntegrand μ ℱ T (fun z ω ↦ ψ z * Z ω) := fun {Z} hZm hZ2 ↦ by
    have hlp : MemLp (Function.uncurry fun z ω ↦ ψ z * Z ω) 2
        (posHalfLineSpaceTimeMeasure.prod μ) := memLp_two_prod_mul' hψ hZ2
    refine ⟨hlp, ?_⟩
    rw [← tensorRightCLM_toLp_ae Z hZ2 hψ hlp (.of_forall fun _ ↦ rfl)]
    exact rectSpanSub_le_comap_tensorRight ha hZm hZ2 hψ_mem
  have hpred := hpred_Z hYm hY2
  refine ⟨hpred, ?_⟩
  let Yn : ℕ → Ω → ℝ := fun n ω ↦ clampNat' n (Y ω)
  have heq_n : ∀ n : ℕ, J (fun z ω ↦ ψ z * Yn n ω) =ᵐ[μ] fun ω ↦ Yn n ω * W ψ ω := fun n ↦ by
    have hYn_m : Measurable[ℱ a] (Yn n) := measurable_const.max (measurable_const.min hYm)
    have hYn_b : MemLp (Yn n) ⊤ μ := clampNat_memLp_top' n hYm
    have hYn_2 : MemLp (Yn n) 2 μ := hYn_b.mono_exponent le_top
    let T_K : K →L[ℝ] lineWalshPredictableSubspace μ ℱ T :=
      { toFun := fun u ↦ ⟨tensorRightCLM (Yn n) hYn_2 u.1,
          rectSpanSub_le_comap_tensorRight ha hYn_m hYn_2 u.2⟩
        map_add' := fun u v ↦ Subtype.ext ((tensorRightCLM (Yn n) hYn_2).map_add u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext ((tensorRightCLM (Yn n) hYn_2).map_smul c u.1)
        cont := ((tensorRightCLM (Yn n) hYn_2).continuous.comp
          continuous_subtype_val).subtype_mk _ }
    let LHS : K →L[ℝ] Lp ℝ 2 μ :=
      (IsLineWalshIntegralFor.toLinearIsometry hJ).toContinuousLinearMap.comp T_K
    have hYn_asm : AEStronglyMeasurable (Yn n) μ :=
      (hYn_m.mono (ℱ.le a) le_rfl).aestronglyMeasurable
    have hYn_norm : ∀ ω, ‖Yn n ω‖ ≤ (n : ℝ) := fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_clampNat_le_nat' n (Y ω)
    let M_Yn := mulBddCLM (Yn n) hYn_asm (n : ℝ) (Nat.cast_nonneg n) hYn_norm
    let RHS : K →L[ℝ] Lp ℝ 2 μ :=
      M_Yn.comp ((whiteNoiseIsometry hJ.whiteNoise).toContinuousLinearMap.comp K.subtypeL)
    have hLR : ∀ u : K, LHS u = RHS u :=
      forAll_span_closure' K _ rfl (isClosed_eq LHS.continuous RHS.continuous)
        (by simp [LHS, RHS]) (fun u v hu hv ↦ by simp [hu, hv]) (fun c u hu ↦ by simp [hu])
        (fun _ hx ↦ by
          rcases hx with ⟨a', b', φ, hφ, ha', hab', hb', hxeq⟩; subst hxeq
          let w := (memLp_lineRectKernel' a' b' hφ).toLp (lineRectKernel' a' b' φ)
          have hw_K : w ∈ K := Submodule.le_topologicalClosure _
            (Submodule.subset_span ⟨a', b', φ, hφ, ha', hab', hb', rfl⟩)
          have hpr := isLinePredictableWalshIntegrand_rect_memLp_two (ha.trans ha') hab' hb' hφ
            (hYn_m.mono (ℱ.mono ha') le_rfl) hYn_2
          have hT_eq : T_K ⟨w, hw_K⟩ = ⟨hpr.1.toLp _, hpr.2⟩ := Subtype.ext <|
            tensorRightCLM_toLp_ae (Yn n) hYn_2 (memLp_lineRectKernel' a' b' hφ) hpr.1
              (.of_forall fun p ↦ by
                by_cases hp : a' < p.1.1 ∧ p.1.1 ≤ b'
                · simp [lineRectKernel', Function.uncurry, hp]
                · simp [lineRectKernel', Function.uncurry, hp])
          have hLHS_ae : (LHS ⟨w, hw_K⟩ : Ω → ℝ) =ᵐ[μ]
              fun ω ↦ Yn n ω * W (lineRectKernel' a' b' φ) ω := by
            change ((IsLineWalshIntegralFor.toLinearIsometry hJ) (T_K ⟨w, hw_K⟩) : Ω → ℝ) =ᵐ[μ] _
            rw [hT_eq]
            exact (IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hpr).trans
              (hJ.rect_eq a' b' (ha.trans ha') hab' hb' φ hφ (Yn n)
                (hYn_m.mono (ℱ.mono ha') le_rfl) hYn_b)
          have hRHS_ae : (RHS ⟨w, hw_K⟩ : Ω → ℝ) =ᵐ[μ]
              fun ω ↦ Yn n ω * W (lineRectKernel' a' b' φ) ω := by
            filter_upwards [mulBddCLM_coeFn (Yn n) hYn_asm (n : ℝ) (Nat.cast_nonneg n) hYn_norm
              (whiteNoiseIsometry hJ.whiteNoise w),
              whiteNoiseIsometry_toLp_ae hJ.whiteNoise (memLp_lineRectKernel' a' b' hφ)]
              with ω h1 h2
            change (M_Yn (whiteNoiseIsometry hJ.whiteNoise w) : Ω → ℝ) ω = _; rw [h1, h2]
          exact Lp.ext (hLHS_ae.trans hRHS_ae.symm))
    have hpred_n := hpred_Z hYn_m hYn_2
    have hT_ψ : T_K ⟨hψ.toLp ψ, hψ_mem⟩ = ⟨hpred_n.1.toLp _, hpred_n.2⟩ := Subtype.ext <|
      tensorRightCLM_toLp_ae (Yn n) hYn_2 hψ hpred_n.1 (.of_forall fun _ ↦ rfl)
    have hLHS_ψ : (LHS ⟨hψ.toLp ψ, hψ_mem⟩ : Ω → ℝ) =ᵐ[μ] J (fun z ω ↦ ψ z * Yn n ω) := by
      change ((IsLineWalshIntegralFor.toLinearIsometry hJ)
        (T_K ⟨hψ.toLp ψ, hψ_mem⟩) : Ω → ℝ) =ᵐ[μ] _
      rw [hT_ψ]; exact IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hpred_n
    have hRHS_ψ : (RHS ⟨hψ.toLp ψ, hψ_mem⟩ : Ω → ℝ) =ᵐ[μ] fun ω ↦ Yn n ω * W ψ ω := by
      filter_upwards [mulBddCLM_coeFn (Yn n) hYn_asm (n : ℝ) (Nat.cast_nonneg n) hYn_norm
        (whiteNoiseIsometry hJ.whiteNoise (hψ.toLp ψ)),
        whiteNoiseIsometry_toLp_ae hJ.whiteNoise hψ] with ω h1 h2
      change (M_Yn (whiteNoiseIsometry hJ.whiteNoise (hψ.toLp ψ)) : Ω → ℝ) ω = _; rw [h1, h2]
    exact hLHS_ψ.symm.trans ((by rw [hLR ⟨hψ.toLp ψ, hψ_mem⟩] :
      (LHS ⟨hψ.toLp ψ, hψ_mem⟩ : Ω → ℝ) =ᵐ[μ] (RHS ⟨hψ.toLp ψ, hψ_mem⟩ : Ω → ℝ)).trans hRHS_ψ)
  exact ae_eq_mul_of_clamp_approx hJ hψ hY2 (fun n ↦ clampNat_memLp_top' n hYm) hpred
    (fun n ↦ hpred_Z (measurable_const.max (measurable_const.min hYm))
      ((clampNat_memLp_top' n hYm).mono_exponent le_top)) heq_n

private lemma indicator_mul_rect_memLp {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {s a : ℝ}
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y)
    (hYb : MemLp Y ⊤ μ) :
    Measurable[ℱ (max a s)] (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * Y ω) ∧
      MemLp (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * Y ω) ⊤ μ := by
  have hYA_m : Measurable[ℱ (max a s)] (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * Y ω) :=
    ((measurable_const.indicator hA).mono (ℱ.mono (le_max_right a s)) le_rfl).mul
      (hYm.mono (ℱ.mono (le_max_left a s)) le_rfl)
  refine ⟨hYA_m, memLp_top_of_bound (hYA_m.mono (ℱ.le _) le_rfl).aestronglyMeasurable
    (eLpNormEssSup Y μ).toReal ?_⟩
  have hne : eLpNormEssSup Y μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hYb.aestronglyMeasurable]; exact hYb.eLpNorm_ne_top
  filter_upwards [eNorm_ae_le_eLpNormEssSup Y μ] with ω hω
  have h1 : ‖A.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 := by by_cases h : ω ∈ A <;> simp [h]
  calc ‖A.indicator (fun _ ↦ (1 : ℝ)) ω * Y ω‖
      = ‖A.indicator (fun _ ↦ (1 : ℝ)) ω‖ * ‖Y ω‖ := norm_mul _ _
    _ ≤ 1 * ‖Y ω‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖Y ω‖ := one_mul _
    _ ≤ (eLpNormEssSup Y μ).toReal := (ENNReal.ofReal_le_iff_le_toReal hne).mp
        (by simpa [Real.eNorm_eq_ofReal_abs] using hω)

private lemma memLp_psiGt {s : ℝ} {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) :
    MemLp (fun z : ℝ × ℝ ↦ if s < z.1 then ψ z else 0) 2 posHalfLineSpaceTimeMeasure :=
  (hψ.indicator (measurableSet_lt (measurable_const (a := s))
    measurable_fst).nullMeasurableSet).ae_eq
    (.of_forall fun z ↦ by by_cases hz : s < z.1 <;> simp [hz])

private lemma psiGt_supp_Ioc (s : ℝ) {T : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) :
    ∀ z : ℝ × ℝ, z.1 ∉ Ioc s T → (if s < z.1 then ψ z else 0) = 0 := fun z hz ↦ by
  by_cases hzs : s < z.1
  · simp [hzs, hsupp z fun hm ↦ hz ⟨hzs, hm.2⟩]
  · simp [hzs]

private lemma future_mul_indicator_mem_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T s : ℝ} (hs0 : 0 ≤ s)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∀ u : lineWalshPredictableSubspace μ ℱ T,
      mulBddCLM (ν := posHalfLineSpaceTimeMeasure.prod μ)
        (fun p : (ℝ × ℝ) × Ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2)
        (((measurable_const.indicator hA).mono (ℱ.le s)
          le_rfl).aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := posHalfLineSpaceTimeMeasure) (ν := μ)))
        1 zero_le_one (fun p ↦ by by_cases h : p.2 ∈ A <;> simp [h])
        (indicatorCLM' {q : (ℝ × ℝ) × Ω | s < q.1.1}
          (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)) u.1) ∈
      lineWalshPredictableSubspace μ ℱ T := by
  let ν := posHalfLineSpaceTimeMeasure.prod μ
  let indA : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hindA_m : Measurable[ℱ s] indA := measurable_const.indicator hA
  have hindA_asm : AEStronglyMeasurable indA μ :=
    (hindA_m.mono (ℱ.le s) le_rfl).aestronglyMeasurable
  have hindA_norm : ∀ ω, ‖indA ω‖ ≤ (1 : ℝ) := fun ω ↦ by by_cases hω : ω ∈ A <;> simp [indA, hω]
  have hindA_2 : MemLp indA 2 μ :=
    (memLp_top_of_bound hindA_asm 1 (.of_forall hindA_norm)).mono_exponent le_top
  let S_fut : Set ((ℝ × ℝ) × Ω) := {q | s < q.1.1}
  have hS_fut : MeasurableSet S_fut :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
  let M_prod : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
    mulBddCLM (ν := ν) (fun p : (ℝ × ℝ) × Ω ↦ indA p.2)
      (hindA_asm.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := posHalfLineSpaceTimeMeasure) (ν := μ)))
      1 zero_le_one (fun p ↦ hindA_norm p.2)
  let Φ : lineWalshPredictableSubspace μ ℱ T →L[ℝ] Lp ℝ 2 ν :=
    M_prod.comp ((indicatorCLM' S_fut hS_fut).comp (lineWalshPredictableSubspace μ ℱ T).subtypeL)
  exact closed_on_lineWalshPredictableSubspace'
    ((Submodule.isClosed_topologicalClosure _).preimage Φ.continuous)
    (by change Φ 0 ∈ _; rw [Φ.map_zero]; exact (lineWalshPredictableSubspace μ ℱ T).zero_mem)
    (fun u v hu hv ↦ by
      change Φ (u + v) ∈ _; rw [Φ.map_add]
      exact (lineWalshPredictableSubspace μ ℱ T).add_mem hu hv)
    (fun c u hu ↦ by
      change Φ (c • u) ∈ _; rw [Φ.map_smul]
      exact (lineWalshPredictableSubspace μ ℱ T).smul_mem c hu)
    (fun ψ hψ hlp hsupp_ψ _ ↦ by
      let ψ' : ℝ × ℝ → ℝ := fun z ↦ if s < z.1 then ψ z else 0
      have hψ' := memLp_psiGt (s := s) hψ
      have hfut : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ' p.1) 2 ν := hψ'.comp_fst μ
      change M_prod (indicatorCLM' S_fut hS_fut (hlp.toLp _)) ∈ _
      rw [indicatorCLM_toLp_ae' S_fut hS_fut hlp hfut (.of_forall fun p ↦ by
          by_cases hp : s < p.1.1 <;> simp [S_fut, ψ', hp]),
        mulBddCLM_toLp_ae _ _ _ _ _ hfut (memLp_two_prod_mul' hψ' hindA_2) (.of_forall fun p ↦
          mul_comm _ _),
        ← tensorRightCLM_toLp_ae indA hindA_2 hψ' (memLp_two_prod_mul' hψ' hindA_2)
          (.of_forall fun _ ↦ rfl)]
      exact rectSpanSub_le_comap_tensorRight hs0 hindA_m hindA_2
        (mem_rectSpanSub_of_supp_Ioc hψ' (psiGt_supp_Ioc s hsupp_ψ)))
    (fun a b φ Y hlp ha hab hbT hφ hYm hYb _ ↦ by
      by_cases hsb : s < b
      · obtain ⟨hYA_m, hYA_b⟩ := indicator_mul_rect_memLp hA hYm hYb
        have hpr := isLinePredictableWalshIntegrand_rect_memLp_two (le_max_of_le_left ha)
          (max_le hab hsb.le) hbT hφ hYA_m (hYA_b.mono_exponent le_top)
        have hfut_lp := memLp_lineRectProd' (max a s) b hφ (hYb.mono_exponent le_top)
        change M_prod (indicatorCLM' S_fut hS_fut (hlp.toLp _)) ∈ _
        rw [indicatorCLM_toLp_ae' S_fut hS_fut hlp hfut_lp (.of_forall fun p ↦ by
            by_cases hp : s < p.1.1 <;> by_cases ha_lt : a < p.1.1 <;>
              by_cases hb_le : p.1.1 ≤ b <;> simp [S_fut, hp, ha_lt, hb_le]),
          mulBddCLM_toLp_ae _ _ _ _ _ hfut_lp hpr.1 (.of_forall fun p ↦ by
            by_cases hp : max a s < p.1.1 ∧ p.1.1 ≤ b
            · simp only [Function.uncurry, hp.1, hp.2, and_self, ite_true, indA]; ring
            · simp only [Function.uncurry, hp, ite_false, mul_zero])]
        exact hpr.2
      · change M_prod (indicatorCLM' S_fut hS_fut (hlp.toLp _)) ∈ _
        rw [indicatorCLM_toLp_ae' S_fut hS_fut hlp MemLp.zero (.of_forall fun p ↦ by
            by_cases hp : s < p.1.1
            · simp [S_fut, hp, show ¬ p.1.1 ≤ b by linarith]
            · simp [S_fut, hp]),
          show (MemLp.zero : MemLp (0 : (ℝ × ℝ) × Ω → ℝ) 2 ν).toLp 0 = 0 from
            Lp.ext ((MemLp.zero : MemLp (0 : (ℝ × ℝ) × Ω → ℝ) 2 ν).coeFn_toLp.trans
              (Lp.coeFn_zero ℝ 2 ν).symm),
          M_prod.map_zero]
        exact (lineWalshPredictableSubspace μ ℱ T).zero_mem)

/-- Multiplying a predictable Walsh integrand supported strictly after time $s \ge 0$ by the
indicator of an $\mathcal{F}_s$-measurable event preserves predictability. -/
theorem IsLineWalshIntegralFor.mul_indicator_mem_predictable {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T s : ℝ} (hs0 : 0 ≤ s)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ s → ∀ ω : Ω, H z ω = 0) :
    IsLinePredictableWalshIntegrand μ ℱ T
      (fun z ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * H z ω) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let indA : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hindA_asm : AEStronglyMeasurable indA μ :=
    ((measurable_const.indicator hA).mono (ℱ.le s) le_rfl).aestronglyMeasurable
  have hindA_norm : ∀ ω, ‖indA ω‖ ≤ (1 : ℝ) := fun ω ↦ by by_cases hω : ω ∈ A <;> simp [indA, hω]
  have hAH_lp : MemLp (Function.uncurry fun z ω ↦ indA ω * H z ω) 2
      (posHalfLineSpaceTimeMeasure.prod μ) :=
    (memLp_top_of_bound (hindA_asm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      1 (.of_forall fun p ↦ hindA_norm p.2)).fun_mul hH.1
  by_cases hsT : s ≤ T
  · refine ⟨hAH_lp, ?_⟩
    let S_fut : Set ((ℝ × ℝ) × Ω) := {q | s < q.1.1}
    have hS_fut : MeasurableSet S_fut :=
      measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
    have heq : hAH_lp.toLp _ = mulBddCLM (ν := posHalfLineSpaceTimeMeasure.prod μ)
        (fun p : (ℝ × ℝ) × Ω ↦ indA p.2)
        (hindA_asm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd) 1 zero_le_one
        (fun p ↦ hindA_norm p.2) (indicatorCLM' S_fut hS_fut (hH.1.toLp _)) := by
      rw [indicatorCLM_toLp_ae' S_fut hS_fut hH.1 hH.1 (.of_forall fun p ↦ by
          by_cases hp : s < p.1.1
          · simp [S_fut, hp]
          · simp [S_fut, hp, Function.uncurry, hsupp p.1 (not_lt.mp hp) p.2]),
        mulBddCLM_toLp_ae _ _ _ _ _ hH.1 hAH_lp (.of_forall fun _ ↦ rfl)]
    rw [heq]; exact future_mul_indicator_mem_sub hs0 hA ⟨hH.1.toLp _, hH.2⟩
  · refine isLinePredictableWalshIntegrand_congr_ae (isLinePredictableWalshIntegrand_zero μ ℱ T) ?_
    filter_upwards [isLinePredictableWalshIntegrand_ae_zero_of_not_mem_Ioc hH] with q hq
    change 0 = indA q.2 * H q.1 q.2
    by_cases hqs : q.1.1 ≤ s
    · simp [hsupp q.1 hqs q.2]
    · simp [hq fun hm ↦ hqs (hm.2.trans (not_le.mp hsT).le)]

/-- **Indicator pull-out property**: for $s \ge 0$, any $\mathcal{F}_s$-measurable event $A$, and
any predictable Walsh integrand $H$ vanishing on $\{r \le s\}$, the Walsh integral of
$\mathbf{1}_A \cdot H$ equals $\mathbf{1}_A \cdot J(H)$ almost surely. -/
theorem IsLineWalshIntegralFor.mul_indicator_ae_eq {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T s : ℝ} (hs0 : 0 ≤ s)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ s → ∀ ω : Ω, H z ω = 0) :
    J (fun z ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * H z ω) =ᵐ[μ]
      fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * J H ω := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  by_cases hsT : s ≤ T
  · let ν : Measure ((ℝ × ℝ) × Ω) := posHalfLineSpaceTimeMeasure.prod μ
    let indA : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
    have hindA_m : Measurable[ℱ s] indA := measurable_const.indicator hA
    have hindA_asm : AEStronglyMeasurable indA μ :=
      (hindA_m.mono (ℱ.le s) le_rfl).aestronglyMeasurable
    have hindA_norm : ∀ ω, ‖indA ω‖ ≤ (1 : ℝ) := fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [indA, hω]
    have hindA_2 : MemLp indA 2 μ :=
      (memLp_top_of_bound hindA_asm 1 (.of_forall hindA_norm)).mono_exponent le_top
    let S_fut : Set ((ℝ × ℝ) × Ω) := {q | s < q.1.1}
    have hS_fut : MeasurableSet S_fut :=
      measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
    let M_prod : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
      mulBddCLM (ν := ν) (fun p : (ℝ × ℝ) × Ω ↦ indA p.2)
        (hindA_asm.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := posHalfLineSpaceTimeMeasure) (ν := μ)))
        1 zero_le_one (fun p ↦ hindA_norm p.2)
    let M_Ω := mulBddCLM indA hindA_asm 1 zero_le_one hindA_norm
    have hfut_mem : ∀ u : lineWalshPredictableSubspace μ ℱ T,
        indicatorCLM' S_fut hS_fut u.1 ∈ lineWalshPredictableSubspace μ ℱ T := fun u ↦ by
      have hgt := isLinePredictableWalshIntegrand_ite_fst_gt (t₀ := s)
        (isLinePredictableWalshIntegrand_curry' u)
      have h1 : indicatorCLM' S_fut hS_fut u.1 = hgt.1.toLp _ := by
        conv_lhs => rw [← Lp.toLp_coeFn u.1 (Lp.memLp u.1)]
        exact indicatorCLM_toLp_ae' S_fut hS_fut (Lp.memLp u.1) hgt.1 (.of_forall fun p ↦ by
          by_cases hp : s < p.1.1 <;> simp [S_fut, Function.uncurry, hp])
      rw [h1]; exact hgt.2
    let futSubCLM : lineWalshPredictableSubspace μ ℱ T →L[ℝ]
        lineWalshPredictableSubspace μ ℱ T :=
      { toFun := fun u ↦ ⟨indicatorCLM' S_fut hS_fut u.1, hfut_mem u⟩
        map_add' := fun u v ↦ Subtype.ext ((indicatorCLM' S_fut hS_fut).map_add u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext ((indicatorCLM' S_fut hS_fut).map_smul c u.1)
        cont := ((indicatorCLM' S_fut hS_fut).continuous.comp
          continuous_subtype_val).subtype_mk _ }
    let mulSubCLM : lineWalshPredictableSubspace μ ℱ T →L[ℝ]
        lineWalshPredictableSubspace μ ℱ T :=
      { toFun := fun u ↦ ⟨M_prod (indicatorCLM' S_fut hS_fut u.1),
          future_mul_indicator_mem_sub hs0 hA u⟩
        map_add' := fun u v ↦ Subtype.ext <| by
          change M_prod (indicatorCLM' S_fut hS_fut (u.1 + v.1)) = _
          rw [(indicatorCLM' S_fut hS_fut).map_add, M_prod.map_add]; rfl
        map_smul' := fun c u ↦ Subtype.ext <| by
          change M_prod (indicatorCLM' S_fut hS_fut (c • u.1)) = _
          rw [(indicatorCLM' S_fut hS_fut).map_smul, M_prod.map_smul]; rfl
        cont := (M_prod.continuous.comp ((indicatorCLM' S_fut hS_fut).continuous.comp
          continuous_subtype_val)).subtype_mk _ }
    let LHS : lineWalshPredictableSubspace μ ℱ T →L[ℝ] Lp ℝ 2 μ :=
      (IsLineWalshIntegralFor.toLinearIsometry hJ).toContinuousLinearMap.comp mulSubCLM
    let RHS : lineWalshPredictableSubspace μ ℱ T →L[ℝ] Lp ℝ 2 μ :=
      M_Ω.comp ((IsLineWalshIntegralFor.toLinearIsometry hJ).toContinuousLinearMap.comp futSubCLM)
    have hLR_eq : ∀ u : lineWalshPredictableSubspace μ ℱ T, LHS u = RHS u :=
      closed_on_lineWalshPredictableSubspace' (isClosed_eq LHS.continuous RHS.continuous)
        (by simp [LHS, RHS])
        (fun u v hu hv ↦ by rw [LHS.map_add, RHS.map_add, hu, hv])
        (fun c u hu ↦ by rw [LHS.map_smul, RHS.map_smul, hu])
        (fun ψ hψ hlp hsupp_ψ hm ↦ Lp.ext <| by
          let ψ' : ℝ × ℝ → ℝ := fun z ↦ if s < z.1 then ψ z else 0
          have hψ' := memLp_psiGt (s := s) hψ
          have hsupp_ψ' := psiGt_supp_Ioc s hsupp_ψ
          have hsupp_ψ'_0 : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ' z = 0 := fun z hz ↦
            hsupp_ψ' z fun hm' ↦ hz ⟨hs0.trans_lt hm'.1, hm'.2⟩
          obtain ⟨hpred_pull, hae_pull⟩ :=
            IsLineWalshIntegralFor.pull_out_factor hs0 hJ hψ' hsupp_ψ' hindA_m hindA_2
          have hpred_det := isLinePredictableWalshIntegrand_det (μ := μ) (ℱ := ℱ) hψ' hsupp_ψ'_0
          have hfut_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ' p.1) 2 ν := hψ'.comp_fst μ
          have hfut_eq : futSubCLM ⟨hlp.toLp _, hm⟩ = ⟨hpred_det.1.toLp _, hpred_det.2⟩ :=
            Subtype.ext <| indicatorCLM_toLp_ae' S_fut hS_fut hlp hpred_det.1 (.of_forall fun p ↦ by
              by_cases hp : s < p.1.1 <;> simp [S_fut, Function.uncurry, hp])
          have hmul_eq : mulSubCLM ⟨hlp.toLp _, hm⟩ = ⟨hpred_pull.1.toLp _, hpred_pull.2⟩ :=
            Subtype.ext <| by
              change M_prod (indicatorCLM' S_fut hS_fut (hlp.toLp _)) = _
              rw [indicatorCLM_toLp_ae' S_fut hS_fut hlp hfut_lp (.of_forall fun p ↦ by
                  by_cases hp : s < p.1.1 <;> simp [S_fut, ψ', hp]),
                mulBddCLM_toLp_ae _ _ _ _ _ hfut_lp hpred_pull.1 (.of_forall fun p ↦ mul_comm _ _)]
          have hLHS_ae : (LHS ⟨hlp.toLp _, hm⟩ : Ω → ℝ) =ᵐ[μ] fun ω ↦ indA ω * W ψ' ω := by
            change ((IsLineWalshIntegralFor.toLinearIsometry hJ)
              (mulSubCLM ⟨hlp.toLp _, hm⟩) : Ω → ℝ) =ᵐ[μ] _
            rw [hmul_eq]
            exact (IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hpred_pull).trans hae_pull
          have hRHS_ae : (RHS ⟨hlp.toLp _, hm⟩ : Ω → ℝ) =ᵐ[μ] fun ω ↦ indA ω * W ψ' ω := by
            change (M_Ω ((IsLineWalshIntegralFor.toLinearIsometry hJ)
              (futSubCLM ⟨hlp.toLp _, hm⟩)) : Ω → ℝ) =ᵐ[μ] _
            rw [hfut_eq]
            filter_upwards [mulBddCLM_coeFn indA hindA_asm 1 zero_le_one hindA_norm _,
              IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hpred_det,
              hJ.det_eq ψ' hψ' hsupp_ψ'_0] with ω h1 h2 h3
            rw [h1, h2, h3]
          exact hLHS_ae.trans hRHS_ae.symm)
        (fun a b φ Y hlp ha hab hbT hφ hYm hYb hm ↦ Lp.ext <| by
          by_cases hsb : s < b
          · let a' := max a s
            have ha'0 : 0 ≤ a' := le_max_of_le_left ha; have ha'b : a' ≤ b := max_le hab hsb.le
            obtain ⟨hYA_m, hYA_b⟩ := indicator_mul_rect_memLp hA hYm hYb
            have hprL := isLinePredictableWalshIntegrand_rect_memLp_two ha'0 ha'b hbT hφ hYA_m
              (hYA_b.mono_exponent le_top)
            have hprR := isLinePredictableWalshIntegrand_rect_memLp_two ha'0 ha'b hbT hφ
              (hYm.mono (ℱ.mono (le_max_left a s)) le_rfl) (hYb.mono_exponent le_top)
            have hfut_eq : futSubCLM ⟨hlp.toLp _, hm⟩ = ⟨hprR.1.toLp _, hprR.2⟩ := Subtype.ext <|
              indicatorCLM_toLp_ae' S_fut hS_fut hlp hprR.1 (.of_forall fun p ↦ by
                by_cases hp : s < p.1.1 <;> by_cases ha_lt : a < p.1.1 <;>
                  by_cases hb_le : p.1.1 ≤ b <;>
                  simp [S_fut, a', Function.uncurry, hp, ha_lt, hb_le])
            have hmul_eq : mulSubCLM ⟨hlp.toLp _, hm⟩ = ⟨hprL.1.toLp _, hprL.2⟩ :=
              Subtype.ext <| by
                change M_prod (indicatorCLM' S_fut hS_fut (hlp.toLp _)) = _
                have hfut_coe : indicatorCLM' S_fut hS_fut (hlp.toLp _) = hprR.1.toLp _ :=
                  congrArg Subtype.val hfut_eq
                rw [hfut_coe, mulBddCLM_toLp_ae _ _ _ _ _ hprR.1 hprL.1 (.of_forall fun p ↦ by
                  by_cases hp : a' < p.1.1 ∧ p.1.1 ≤ b
                  · simp only [Function.uncurry, hp.1, hp.2, and_self, ite_true, indA]; ring
                  · simp only [Function.uncurry, hp, ite_false, mul_zero])]
            have hLHS_ae : (LHS ⟨hlp.toLp _, hm⟩ : Ω → ℝ) =ᵐ[μ]
                fun ω ↦ (indA ω * Y ω) * W (lineRectKernel' a' b φ) ω := by
              change ((IsLineWalshIntegralFor.toLinearIsometry hJ)
                (mulSubCLM ⟨hlp.toLp _, hm⟩) : Ω → ℝ) =ᵐ[μ] _
              rw [hmul_eq]; exact (IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hprL).trans
                (hJ.rect_eq a' b ha'0 ha'b hbT φ hφ _ hYA_m hYA_b)
            have hRHS_ae : (RHS ⟨hlp.toLp _, hm⟩ : Ω → ℝ) =ᵐ[μ]
                fun ω ↦ (indA ω * Y ω) * W (lineRectKernel' a' b φ) ω := by
              change (M_Ω ((IsLineWalshIntegralFor.toLinearIsometry hJ)
                (futSubCLM ⟨hlp.toLp _, hm⟩)) : Ω → ℝ) =ᵐ[μ] _
              rw [hfut_eq]
              filter_upwards [mulBddCLM_coeFn indA hindA_asm 1 zero_le_one hindA_norm _,
                IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hprR,
                hJ.rect_eq a' b ha'0 ha'b hbT φ hφ Y
                  (hYm.mono (ℱ.mono (le_max_left a s)) le_rfl) hYb] with ω h1 h2 h3
              rw [h1, h2]
              have h3' : J (fun z ω ↦ if a' < z.1 ∧ z.1 ≤ b then φ z.2 * Y ω else 0) ω =
                  Y ω * W (lineRectKernel' a' b φ) ω := h3
              rw [h3', mul_assoc]
            exact hLHS_ae.trans hRHS_ae.symm
          · have hfut_0 : futSubCLM ⟨hlp.toLp _, hm⟩ = 0 := Subtype.ext <| by
              change indicatorCLM' S_fut hS_fut (hlp.toLp _) = 0
              rw [indicatorCLM_toLp_ae' S_fut hS_fut hlp MemLp.zero (.of_forall fun p ↦ by
                  by_cases hp : s < p.1.1
                  · simp [S_fut, hp, show ¬ p.1.1 ≤ b by linarith]
                  · simp [S_fut, hp]),
                show (MemLp.zero : MemLp (0 : (ℝ × ℝ) × Ω → ℝ) 2 ν).toLp 0 = 0 from
                  Lp.ext ((MemLp.zero : MemLp (0 : (ℝ × ℝ) × Ω → ℝ) 2 ν).coeFn_toLp.trans
                    (Lp.coeFn_zero ℝ 2 ν).symm)]
            have hmul_0 : mulSubCLM ⟨hlp.toLp _, hm⟩ = 0 := Subtype.ext <| by
              change M_prod (futSubCLM ⟨hlp.toLp _, hm⟩).1 = 0; rw [hfut_0]; exact M_prod.map_zero
            change (LHS ⟨hlp.toLp _, hm⟩ : Ω → ℝ) =ᵐ[μ] (RHS ⟨hlp.toLp _, hm⟩ : Ω → ℝ)
            have hL0 : LHS ⟨hlp.toLp _, hm⟩ = 0 := by
              change (IsLineWalshIntegralFor.toLinearIsometry hJ)
                (mulSubCLM ⟨hlp.toLp _, hm⟩) = 0
              rw [hmul_0, map_zero]
            have hR0 : RHS ⟨hlp.toLp _, hm⟩ = 0 := by
              change M_Ω ((IsLineWalshIntegralFor.toLinearIsometry hJ)
                (futSubCLM ⟨hlp.toLp _, hm⟩)) = 0
              rw [hfut_0, map_zero, map_zero]
            rw [hL0, hR0])
    let u : lineWalshPredictableSubspace μ ℱ T := ⟨hH.1.toLp _, hH.2⟩
    have hpred_AH := IsLineWalshIntegralFor.mul_indicator_mem_predictable hs0 hJ hA hH hsupp
    have hfut_u : futSubCLM u = u := Subtype.ext <|
      indicatorCLM_toLp_ae' S_fut hS_fut hH.1 hH.1 (.of_forall fun p ↦ by
        by_cases hp : s < p.1.1
        · simp [S_fut, hp]
        · simp [S_fut, hp, Function.uncurry, hsupp p.1 (not_lt.mp hp) p.2])
    have hmul_u : mulSubCLM u = ⟨hpred_AH.1.toLp _, hpred_AH.2⟩ := Subtype.ext <| by
      change M_prod (indicatorCLM' S_fut hS_fut u.1) = _
      have hfut_coe : indicatorCLM' S_fut hS_fut u.1 = u.1 := congrArg Subtype.val hfut_u
      rw [hfut_coe]
      exact mulBddCLM_toLp_ae _ _ _ _ _ hH.1 hpred_AH.1 (.of_forall fun _ ↦ rfl)
    have hLHS_u : (LHS u : Ω → ℝ) =ᵐ[μ] J (fun z ω ↦ indA ω * H z ω) := by
      change ((IsLineWalshIntegralFor.toLinearIsometry hJ) (mulSubCLM u) : Ω → ℝ) =ᵐ[μ] _
      rw [hmul_u]; exact IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hpred_AH
    have hRHS_u : (RHS u : Ω → ℝ) =ᵐ[μ] fun ω ↦ indA ω * J H ω := by
      change (M_Ω ((IsLineWalshIntegralFor.toLinearIsometry hJ) (futSubCLM u)) : Ω → ℝ) =ᵐ[μ] _
      rw [hfut_u]
      filter_upwards [mulBddCLM_coeFn indA hindA_asm 1 zero_le_one hindA_norm _,
        IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hH] with ω h1 h2
      rw [h1, h2]
    exact hLHS_u.symm.trans ((by rw [hLR_eq u] :
      (LHS u : Ω → ℝ) =ᵐ[μ] (RHS u : Ω → ℝ)).trans hRHS_u)
  · have hae_H : Function.uncurry H =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
        Function.uncurry (0 : ℝ × ℝ → Ω → ℝ) := by
      filter_upwards [isLinePredictableWalshIntegrand_ae_zero_of_not_mem_Ioc hH] with q hq
      change H q.1 q.2 = 0
      by_cases hqs : q.1.1 ≤ s
      · exact hsupp q.1 hqs q.2
      · exact hq fun hm ↦ hqs (hm.2.trans (not_le.mp hsT).le)
    have hae_AH : Function.uncurry (fun z ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * H z ω) =ᵐ[
        posHalfLineSpaceTimeMeasure.prod μ] Function.uncurry (0 : ℝ × ℝ → Ω → ℝ) :=
      hae_H.mono fun q hq ↦ by
        change A.indicator (fun _ ↦ (1 : ℝ)) q.2 * H q.1 q.2 = 0
        change H q.1 q.2 = 0 at hq; simp [hq]
    have hpred_AH := IsLineWalshIntegralFor.mul_indicator_mem_predictable hs0 hJ hA hH hsupp
    filter_upwards [(IsLineWalshIntegralFor.congr_ae hJ hpred_AH hae_AH).trans hJ.map_zero_ae_eq,
      (IsLineWalshIntegralFor.congr_ae hJ hH hae_H).trans hJ.map_zero_ae_eq] with ω h1 h2
    rw [h1, h2, Pi.zero_apply, mul_zero]

end FactorizationAndIndicator

end ProbabilityTheory.SheCore
