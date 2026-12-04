/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletHunt.OnePointTopology
public import PaperLib.Probability.MarkovProcess.DirichletHunt.RegularCoreNest
public import PaperLib.Probability.MarkovProcess.FukushimaDirichlet
public import Mathlib.Probability.Kernel.Basic

import PaperLib.Probability.MarkovProcess.DirichletHunt.SemigroupRegularity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Raw Rational-Time Markov Kernels via Riesz–Markov–Kakutani

Constructs raw rational-time Borel Markov kernels `p0 q` on `(OnePoint E, borel (OnePoint E))`
associated with a regular symmetric Dirichlet form `ℰ` on a locally compact, Hausdorff,
second-countable space `E` with a Radon-finite reference measure `m`:

1. Measurability, polar-set, capacity, and one-point compactification helpers, including
   uniqueness of probability measures on `(OnePoint E, borel (OnePoint E))` from integrals on a
   dense lattice core.
2. Riesz–Markov–Kakutani extension of the quasi-continuous semigroup modifications `rcn.sgMod q`
   from a countable regular core `B₀` to `m`-symmetric Borel Markov kernels `p0 q`, together with
   quasi-everywhere open-set equilibrium bounds, polar-set invariance, and representation of the
   semigroup on bounded quasi-continuous domain elements.

All results are proved under standard Lean axioms with zero external axioms.
-/

public section

universe u

open CompactlySupportedContinuousMap Filter MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory
  Topology

open ProbabilityTheory ProbabilityTheory.SymmetricDirichletForm

namespace PaperLib.ProbabilityTheory.SymmetricDirichletForm

/-! ### Section 1: Measurability, Capacity, and One-Point Helpers -/

section Helpers

variable {E : Type u} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {m : Measure E}

/-- Embed a positive rational time parameter into `ℝ≥0`. -/
abbrev qToNN (q : {q : ℚ // 0 < q}) : ℝ≥0 := ⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩

/-- Unfolding lemma for `qToNN`. -/
theorem qToNN_def (q : {q : ℚ // 0 < q}) :
    qToNN q = ⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩ := rfl

/-- Embed a compactly supported continuous function into `Lp ℝ 2 m`. -/
noncomputable abbrev toLpCc [IsFiniteMeasureOnCompacts m] (f : C_c(E, ℝ)) :
    Lp ℝ 2 m :=
  (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ)

/-- Unfolding lemma for `toLpCc`. -/
theorem toLpCc_def [IsFiniteMeasureOnCompacts m] (f : C_c(E, ℝ)) :
    toLpCc (m := m) f = (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) := rfl

omit [BorelSpace E] in
/-- The empty set has zero `ℰ`-capacity. -/
theorem isPolarZero_empty (ℰ : SymmetricDirichletForm m) : ℰ.IsPolarZero (∅ : Set E) := by
  rw [ℰ.isPolarZero_iff, ℰ.cap_empty]

omit [BorelSpace E] in
/-- A countable intersection of sets with capacities bounded by `8⁻¹ ^ k` is polar. -/
theorem isPolarZero_iInter_of_cap_lt (ℰ : SymmetricDirichletForm m) {U : ℕ → Set E}
    (hU : ∀ k, ℰ.cap (U k) < (8 : ℝ≥0∞)⁻¹ ^ k) : ℰ.IsPolarZero (⋂ k, U k) := by
  rw [ℰ.isPolarZero_iff]
  exact le_antisymm
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
      fun k ↦ (ℰ.cap_mono (iInter_subset U k)).trans (hU k).le) bot_le

omit [BorelSpace E] in
/-- A countable union of polar sets is polar. -/
theorem isPolarZero_iUnion_countable {ι : Type*} [Countable ι]
    (ℰ : SymmetricDirichletForm m) {A : ι → Set E} (hA : ∀ i, ℰ.IsPolarZero (A i)) :
    ℰ.IsPolarZero (⋃ i, A i) := by
  by_cases hne : Nonempty ι
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine (isPolarZero_iUnion (ℰ := ℰ) (A := fun n ↦ A (e n))
      fun n ↦ hA (e n)).mono fun _ hx ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx; obtain ⟨n, rfl⟩ := he i; exact mem_iUnion.mpr ⟨n, hi⟩
  · rw [show (⋃ i, A i) = ∅ by ext; simpa using fun i ↦ (hne ⟨i⟩).elim]
    exact isPolarZero_empty ℰ

omit [BorelSpace E] in
/-- The union of two polar sets is polar. -/
theorem isPolarZero_union (ℰ : SymmetricDirichletForm m) {A B : Set E}
    (hA : ℰ.IsPolarZero A) (hB : ℰ.IsPolarZero B) : ℰ.IsPolarZero (A ∪ B) :=
  (isPolarZero_iUnion_countable (ι := Bool) ℰ (A := fun b ↦ bif b then A else B)
    (fun b ↦ by cases b <;> assumption)).mono fun _ h ↦
      h.elim (fun h ↦ mem_iUnion.mpr ⟨true, h⟩) (fun h ↦ mem_iUnion.mpr ⟨false, h⟩)

/-- A polar set is avoided `m`-almost everywhere. -/
theorem ae_notMem_of_isPolarZero (ℰ : SymmetricDirichletForm m) {A : Set E}
    (hA : ℰ.IsPolarZero A) : ∀ᵐ x ∂m, x ∉ A := by
  rw [ae_iff]; change m {x | ¬x ∉ A} = 0; simp only [not_not]
  exact (measure_eq_zero_of_isPolarZero ℰ) hA

omit [BorelSpace E] in
private lemma isQuasiContinuous_of_eqOn_compl_iInter (ℰ : SymmetricDirichletForm m)
    {U : ℕ → Set E} (hUo : ∀ k, IsOpen (U k)) (hUc : ∀ k, ℰ.cap (U k) < (8 : ℝ≥0∞)⁻¹ ^ k)
    {f g : E → ℝ} (hf : ∀ k, ContinuousOn f (U k)ᶜ)
    (hfg : ∀ x, x ∉ (⋂ k, U k) → g x = f x) :
    ℰ.IsQuasiContinuous g := by
  rw [ℰ.isQuasiContinuous_iff]; intro ε hε
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (8 : ℝ≥0∞)⁻¹ < 1)).eventually (gt_mem_nhds hε)).exists
  exact ⟨U k, hUo k, (hUc k).trans hk,
    (hf k).congr fun x hx ↦ hfg x fun h ↦ hx (mem_iInter.mp h k)⟩

private lemma measurable_of_continuousOn_nest {U : ℕ → Set E} (hUo : ∀ k, IsOpen (U k))
    {N : Set E} (hNm : MeasurableSet N) (hsub : (⋂ k, U k) ⊆ N) {f g : E → ℝ}
    (hg_cont : ∀ k, ContinuousOn g (U k)ᶜ) (hfg : ∀ x, x ∉ N → f x = g x)
    (hf_zero : ∀ x ∈ N, f x = 0) : Measurable f := fun s hs ↦ by
  classical
  rw [show f ⁻¹' s = (if (0 : ℝ) ∈ s then N else ∅) ∪
      ⋃ k : ℕ, (Nᶜ ∩ ((U k)ᶜ ∩ g ⁻¹' s)) by
    ext x; by_cases hxN : x ∈ N
    · simp only [mem_preimage, hf_zero x hxN, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
      split_ifs with h0 <;> simp [hxN, h0]
    · have ⟨k, hk⟩ : ∃ k, x ∈ (U k)ᶜ := by
        by_contra h; push Not at h
        exact hxN (hsub (mem_iInter.mpr fun k ↦ by simpa using h k))
      simp only [mem_preimage, hfg x hxN, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
      refine ⟨fun hx ↦ Or.inr ⟨k, hxN, hk, hx⟩,
        fun h ↦ h.elim (fun h' ↦ ?_) (fun ⟨_, _, _, hx⟩ ↦ hx)⟩
      split_ifs at h' <;> [exact (hxN h').elim; exact h'.elim]]
  refine MeasurableSet.union (by split_ifs <;> [exact hNm; exact MeasurableSet.empty])
    (MeasurableSet.iUnion fun k ↦ hNm.compl.inter ?_)
  have himg := (MeasurableEmbedding.subtype_coe
    (hUo k).isClosed_compl.measurableSet).measurableSet_image.mpr
    ((continuousOn_iff_continuous_domRestrict.mp (hg_cont k)).measurable hs)
  convert himg using 1; ext x
  simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_image, Subtype.exists,
    exists_and_right, exists_eq_right]; tauto

omit [BorelSpace E] in
/-- Quasi-continuous modifications of domain elements whose `ℰ₁`-energies decay as `(1 / 8) ^ k`
converge to `0` quasi-everywhere. -/
theorem isPolarZero_not_tendsto_zero_of_innerOne_le (ℰ : SymmetricDirichletForm m)
    {u : ℕ → ℰ.domain} {u_tilde : ℕ → E → ℝ} (hu_qc : ∀ k, ℰ.IsQuasiContinuous (u_tilde k))
    (hu_ae : ∀ k, u_tilde k =ᵐ[m] (u k : E → ℝ))
    (hu_en : ∀ k, ℰ.innerOne (u k) (u k) ≤ (1 / 8 : ℝ) ^ k) :
    ℰ.IsPolarZero {x | ¬ Tendsto (fun k ↦ u_tilde k x) atTop (𝓝 0)} := by
  let B : ℕ → Set E := fun k ↦ {x | (1 / 2 : ℝ) ^ k < |u_tilde k x|}
  have hB_cap : ∀ k, ℰ.cap (B k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := fun k ↦
    ((chebyshev_cap_le_of_isQuasiContinuous (ℰ := ℰ)) (hu_qc k) (hu_ae k) (lam := (1 / 2 : ℝ) ^ k)
      (by positivity)).trans <| (ENNReal.ofReal_le_ofReal (q := (1 / 2 : ℝ) ^ k) (by
        rw [div_le_iff₀ (by positivity)]
        exact (hu_en k).trans_eq (by
          rw [show (1 / 8 : ℝ) = 1 / 2 * (1 / 2) ^ 2 by norm_num,
            mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]))).trans_eq (by
        rw [ENNReal.ofReal_pow (by positivity), one_div,
          ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num)
  have hC_pol : ℰ.IsPolarZero (⋂ j : ℕ, ⋃ k : ℕ, B (j + k)) := by
    rw [ℰ.isPolarZero_iff]; refine le_antisymm (ge_of_tendsto' (by
      have h0 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul h0 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)))
      fun j ↦ ((ℰ.cap_mono (iInter_subset _ j)).trans (ℰ.cap_countable_subadditive _)).trans <|
        (tsum_le_tsum fun k ↦ hB_cap (j + k)).trans_eq <| by
          simp_rw [pow_add]; rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_comm]
          congr 1
          have h2 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
            rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
          rw [ENNReal.sub_eq_of_eq_add (by norm_num) h2.symm, inv_inv]) bot_le
  refine hC_pol.mono fun x hx ↦ ?_
  by_contra hxC; simp only [mem_iInter, mem_iUnion, not_forall, not_exists] at hxC
  obtain ⟨j, hj⟩ := hxC; apply hx; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun k ↦ (1 / 2 : ℝ) ^ k)
    (eventually_atTop.mpr ⟨j, fun k hk ↦ ?_⟩)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa only [B, mem_ofPred_eq, not_lt, Real.norm_eq_abs, abs_abs] using hj r

omit [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma option_elim_infty {α : Type*} (a : α) (f : E → α) :
    Option.elim (OnePoint.infty : OnePoint E) a f = a := rfl

omit [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma option_elim_some {α : Type*} (a : α) (f : E → α) (x : E) :
    Option.elim (OnePoint.some x : OnePoint E) a f = f x := rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of a zero-extended function on `(OnePoint.some '' U)ᶜ` restricts to continuity on
`Uᶜ`. -/
theorem continuousOn_comp_onePoint_coe {U : Set E} {f : E → ℝ}
    (hf : ContinuousOn (fun y : OnePoint E ↦ Option.elim y 0 f) (OnePoint.some '' U)ᶜ) :
    ContinuousOn f Uᶜ :=
  (hf.comp OnePoint.continuous_coe.continuousOn fun _ hx ↦ by
    simp only [mem_compl_iff, mem_image, not_exists, not_and] at hx ⊢
    exact fun _ hx' h' ↦ hx (Option.some_injective E h' ▸ hx')).congr fun _ _ ↦ rfl

/-- Clamping a function continuous on the complements of a capacity nest and setting it to `0` on
the intersection yields a Borel-measurable, quasi-continuous function. -/
theorem clamped_nest_meas_qc (ℰ : SymmetricDirichletForm m)
    {U : ℕ → Set E} (hUo : ∀ k, IsOpen (U k)) (hUc : ∀ k, ℰ.cap (U k) < (8 : ℝ≥0∞)⁻¹ ^ k)
    {g h : E → ℝ} (hg : ∀ k, ContinuousOn g (U k)ᶜ) (a b : ℝ)
    (hh_eq : ∀ x, x ∉ ⋂ k, U k → h x = max a (min b (g x)))
    (hh_zero : ∀ x ∈ ⋂ k, U k, h x = 0) : Measurable h ∧ ℰ.IsQuasiContinuous h := by
  have hc : ∀ k, ContinuousOn (fun x ↦ max a (min b (g x))) (U k)ᶜ := fun k ↦
    (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn (hg k)
  exact ⟨measurable_of_continuousOn_nest hUo
      (MeasurableSet.iInter fun k ↦ (hUo k).measurableSet) subset_rfl hc hh_eq hh_zero,
    isQuasiContinuous_of_eqOn_compl_iInter ℰ hUo hUc hc hh_eq⟩

private lemma measurable_option_elim {α : Type*} [MeasurableSpace α]
    [T2Space E] (a : α) {f : E → α} (hf : Measurable f) :
    @Measurable (OnePoint E) α (borel (OnePoint E)) _ (fun y ↦ Option.elim y a f) := by
  classical
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  intro s hs
  rw [show (fun y : OnePoint E ↦ Option.elim y a f) ⁻¹' s =
      (OnePoint.some '' (f ⁻¹' s)) ∪ (if a ∈ s then {OnePoint.infty} else ∅) by
    ext y; cases y with
    | infty => by_cases ha : a ∈ s <;> simp [option_elim_infty, ha, OnePoint.coe_ne_infty]
    | coe x => by_cases ha : a ∈ s <;> simp [option_elim_some, ha, OnePoint.coe_ne_infty]]
  exact MeasurableSet.union ((measurableSet_onePoint_some_image_iff (E := E)).mpr (hf hs))
    (by split_ifs <;> [exact measurableSet_singleton _; exact MeasurableSet.empty])

omit [MeasurableSpace E] [BorelSpace E] in
/-- The zero-at-infinity extension of a compactly supported continuous function is integrable
against any finite Borel measure on `OnePoint E`. -/
theorem integrable_option_elim_cc
    [MeasurableSpace (OnePoint E)] [BorelSpace (OnePoint E)]
    (ρ : Measure (OnePoint E)) [IsFiniteMeasure ρ] (g : C_c(E, ℝ)) :
    Integrable (fun y : OnePoint E ↦ Option.elim y 0 (g : E → ℝ)) ρ := by
  rw [show (fun y : OnePoint E ↦ Option.elim y 0 (g : E → ℝ)) = onePointExtendCc g from
    funext fun y ↦ (onePointExtendCc_eq_option_elim g y).symm]
  exact (onePointExtendCc g).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every compactly supported continuous function on `E` is uniformly bounded. -/
theorem exists_bound_cc (g : C_c(E, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, |g x| ≤ M := by
  classical
  by_cases hne : (tsupport (g : E → ℝ)).Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := g.hasCompactSupport.exists_isMaxOn hne g.continuous.abs.continuousOn
    exact ⟨|g x₀|, abs_nonneg _, fun x ↦ if hx : x ∈ tsupport (g : E → ℝ) then hx₀ hx
      else by rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact abs_nonneg _⟩
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x ∉ tsupport (g : E → ℝ) := by
      rw [not_nonempty_iff_eq_empty.mp hne]; exact notMem_empty x
    rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]

/-- Decomposition of `toLpCc f` into its positive and negative parts in `Lp ℝ 2 m`. -/
theorem lp_pos_sub_neg_cc [IsFiniteMeasureOnCompacts m] (f : C_c(E, ℝ)) :
    toLpCc (m := m) f = toLpCc (m := m) (f ⊔ 0) - toLpCc (m := m) ((0 - f) ⊔ 0) :=
  Lp.ext (by
    filter_upwards [(memLp_two_of_cc (m := m) f).coeFn_toLp,
      Lp.coeFn_sub (toLpCc (m := m) (f ⊔ 0)) (toLpCc (m := m) ((0 - f) ⊔ 0)),
      (memLp_two_of_cc (m := m) (f ⊔ 0)).coeFn_toLp,
      (memLp_two_of_cc (m := m) ((0 - f) ⊔ 0)).coeFn_toLp] with x a b c d
    rw [a, b, Pi.sub_apply, c, d]; change f x = max (f x) 0 - max (0 - f x) 0
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring)

omit [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma indicator_eq_iSup_ofReal {W : Set E} {φ : ℕ → E → ℝ}
    (hφ_bnd : ∀ n z, 0 ≤ φ n z ∧ φ n z ≤ W.indicator (fun _ ↦ (1 : ℝ)) z)
    (hφ_tend : ∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 (W.indicator (fun _ ↦ (1 : ℝ)) z)))
    (z : E) :
    W.indicator (1 : E → ℝ≥0∞) z = ⨆ n, ENNReal.ofReal (φ n z) := by
  by_cases hzW : z ∈ W
  · rw [indicator_of_mem hzW]; refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
    · have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hφ_tend z)
      simp only [Function.comp_def, indicator_of_mem hzW, ENNReal.ofReal_one] at ht
      exact le_of_tendsto' ht fun n ↦ le_iSup (fun k ↦ ENNReal.ofReal (φ k z)) n
    · have hle := (hφ_bnd n z).2; simp only [indicator_of_mem hzW] at hle
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one
  · rw [indicator_of_notMem hzW]; symm; refine iSup_eq_bot.mpr fun n ↦ ?_
    have hle := (hφ_bnd n z).2; simp only [indicator_of_notMem hzW] at hle
    simp [le_antisymm hle (hφ_bnd n z).1]

private lemma lintegral_option_elim_indicator
    (μ : @Measure (OnePoint E) (borel (OnePoint E))) {A : Set E} (hAm : MeasurableSet A)
    (c : ℝ≥0∞) :
    ∫⁻ y : OnePoint E, Option.elim y 0 (A.indicator fun _ ↦ c) ∂μ =
      c * μ (OnePoint.some '' A) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  rw [show (fun y : OnePoint E ↦ Option.elim y 0 (A.indicator fun _ ↦ c)) =
      (OnePoint.some '' A).indicator (fun _ ↦ c) by
    ext y; cases y with
    | infty => simp [OnePoint.coe_ne_infty, option_elim_infty]
    | coe z => by_cases hz : z ∈ A <;> simp [option_elim_some, hz],
    lintegral_indicator_const ((measurableSet_onePoint_some_image_iff (E := E)).mpr hAm)]

/-- Two Borel probability measures on `OnePoint E` agreeing on the zero-at-infinity extensions of a
uniformly dense lattice core `B₀ ⊆ C_c(E, ℝ)` are equal. -/
theorem ext_prob_onePoint_of_integral_core
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    {B₀ : Set C_c(E, ℝ)} (hB₀_zero : (0 : C_c(E, ℝ)) ∈ B₀)
    (hB₀_dense : ∀ (g : C_c(E, ℝ)) (ε : ℝ), 0 < ε → ∃ f ∈ B₀, ∀ x : E, |f x - g x| < ε)
    (hB₀_sup : ∀ f ∈ B₀, ∀ g ∈ B₀, f ⊔ g ∈ B₀)
    (hB₀_cut : ∀ (q : ℚ) (hq : 0 < q) (f : C_c(E, ℝ)), f ∈ B₀ →
      compactlySupportedShiftPos f (q : ℝ) (Rat.cast_pos.mpr hq) ∈ B₀)
    (hB₀_min1 : ∀ f ∈ B₀, compactlySupportedMinOne f ∈ B₀)
    {μ ν : @Measure (OnePoint E) (borel (OnePoint E))}
    (hμ : @IsProbabilityMeasure (OnePoint E) (borel (OnePoint E)) μ)
    (hν : @IsProbabilityMeasure (OnePoint E) (borel (OnePoint E)) ν)
    (hEq : ∀ f : B₀, ∫ y, Option.elim y 0 (f.1 : E → ℝ) ∂μ =
      ∫ y, Option.elim y 0 (f.1 : E → ℝ) ∂ν) : μ = ν := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have _ : IsProbabilityMeasure μ := hμ; have _ : IsProbabilityMeasure ν := hν
  have hOpen_E : ∀ W : Set E, IsOpen W → μ (OnePoint.some '' W) = ν (OnePoint.some '' W) := by
    intro W hWo
    obtain ⟨φ, hφB₀, hφ_mono, hφ_bnd, hφ_tend⟩ := exists_monotone_tendsto_indicator_open
      (fun f _ hε ↦ hB₀_dense f _ hε) (fun g hg q hq ↦ hB₀_cut q hq g hg)
      hB₀_sup hB₀_min1 hB₀_zero hWo
    have hind : ∀ y : OnePoint E, (OnePoint.some '' W).indicator 1 y =
        ⨆ n, ENNReal.ofReal (Option.elim y 0 (φ n : E → ℝ)) := fun y ↦ by
      cases y with
      | infty => simp [OnePoint.coe_ne_infty, option_elim_infty]
      | coe x =>
        simp_rw [option_elim_some]
        rw [← indicator_eq_iSup_ofReal hφ_bnd hφ_tend x]
        by_cases hxW : x ∈ W <;> simp [hxW]
    have hμ_m := (measurableSet_onePoint_some_image_iff (E := E)).mpr hWo.measurableSet
    have hfm : ∀ n, Measurable (fun y : OnePoint E ↦
        ENNReal.ofReal (Option.elim y 0 (φ n : E → ℝ))) := fun n ↦
      (measurable_option_elim 0 (φ n).continuous.measurable).ennreal_ofReal
    have hmo : Monotone (fun n (y : OnePoint E) ↦
        ENNReal.ofReal (Option.elim y 0 (φ n : E → ℝ))) := fun _ _ hab y ↦ by
      cases y with
      | infty => exact le_rfl
      | coe x => exact ENNReal.ofReal_le_ofReal (hφ_mono hab x)
    rw [← lintegral_indicator_one hμ_m, ← lintegral_indicator_one hμ_m]
    simp_rw [hind]; rw [lintegral_iSup hfm hmo, lintegral_iSup hfm hmo]
    refine iSup_congr fun n ↦ ?_
    have hnn : ∀ y : OnePoint E, 0 ≤ Option.elim y 0 (φ n : E → ℝ) := fun y ↦ by
      cases y with | infty => exact le_rfl | coe x => exact (hφ_bnd n x).1
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_option_elim_cc μ (φ n))
        (.of_forall hnn),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_option_elim_cc ν (φ n)) (.of_forall hnn),
      hEq ⟨φ n, hφB₀ n⟩]
  refine Measure.ext_of_generateFrom_of_iUnion {U : Set (OnePoint E) | IsOpen U}
    (fun _ ↦ Set.univ) rfl isPiSystem_isOpen (iUnion_const _)
    (fun _ ↦ (isOpen_univ : IsOpen (Set.univ : Set (OnePoint E))))
    (fun _ ↦ measure_ne_top μ _) fun U hUo ↦ ?_
  have hW_o : IsOpen (OnePoint.some ⁻¹' U) := hUo.preimage OnePoint.continuous_coe
  by_cases hinf : (OnePoint.infty : OnePoint E) ∈ U
  · have hsplit : U = (OnePoint.some '' (OnePoint.some ⁻¹' U)) ∪ {OnePoint.infty} := by
      ext y; cases y <;> simp [hinf, OnePoint.coe_ne_infty]
    have hdisj : Disjoint (OnePoint.some '' (OnePoint.some ⁻¹' U)) {OnePoint.infty} :=
      Set.disjoint_singleton_right.mpr fun ⟨x, _, hx⟩ ↦ OnePoint.coe_ne_infty x hx
    have hcomp : ({OnePoint.infty} : Set (OnePoint E)) = (OnePoint.some '' Set.univ)ᶜ := by
      ext y; cases y <;> simp
    have huniv_m := (measurableSet_onePoint_some_image_iff (E := E)).mpr MeasurableSet.univ
    rw [hsplit, measure_union hdisj (measurableSet_singleton _),
      measure_union hdisj (measurableSet_singleton _), hOpen_E _ hW_o, hcomp,
      measure_compl huniv_m (measure_ne_top μ _), measure_compl huniv_m (measure_ne_top ν _),
      measure_univ, measure_univ, hOpen_E Set.univ isOpen_univ]
  · rw [show U = OnePoint.some '' (OnePoint.some ⁻¹' U) by
      ext y; cases y <;> simp [hinf, OnePoint.coe_ne_infty]]
    exact hOpen_E _ hW_o

end Helpers

/-! ### Section 2: Riesz–Markov–Kakutani Raw Rational Kernels -/

section RawKernels

variable {E : Type u} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsFiniteMeasureOnCompacts m]

/-- Countable uniformly dense regular core `B₀ ⊆ C_c(E, ℝ) ∩ ℰ.domain` together with a
simultaneous regular core nest for `ℰ`. -/
structure CoreProps (ℰ : SymmetricDirichletForm m) where
  /-- Countable regular core `B₀ ⊆ C_c(E, ℝ)`. -/
  B₀ : Set C_c(E, ℝ)
  /-- Countability of `B₀`. -/
  count : B₀.Countable
  /-- Membership of `0` in `B₀`. -/
  zero : (0 : C_c(E, ℝ)) ∈ B₀
  /-- Every element of `B₀` lies in the Dirichlet form domain. -/
  dom : ∀ f ∈ B₀, toLpCc (m := m) f ∈ ℰ.domain
  /-- Uniform density of `B₀` in `C_c(E, ℝ)`. -/
  dense : ∀ (g : C_c(E, ℝ)) (ε : ℝ), 0 < ε → ∃ f ∈ B₀, ∀ x : E, |f x - g x| < ε
  /-- Closure of `B₀` under ring and lattice operations. -/
  ops : ∀ f ∈ B₀, ∀ g ∈ B₀, f + g ∈ B₀ ∧ f - g ∈ B₀ ∧ f * g ∈ B₀ ∧ f ⊔ g ∈ B₀ ∧ f ⊓ g ∈ B₀
  /-- Closure of `B₀` under rational scalar multiplication. -/
  smul : ∀ (q : ℚ) (f : C_c(E, ℝ)), f ∈ B₀ → (q : ℝ) • f ∈ B₀
  /-- Closure of `B₀` under positive rational downward shifts. -/
  cut : ∀ (q : ℚ) (hq : 0 < q) (f : C_c(E, ℝ)), f ∈ B₀ →
    compactlySupportedShiftPos f (q : ℝ) (Rat.cast_pos.mpr hq) ∈ B₀
  /-- Closure of `B₀` under `[0, 1]`-clamping. -/
  min1 : ∀ f ∈ B₀, compactlySupportedMinOne f ∈ B₀
  /-- Simultaneous regular core nest for `B₀`. -/
  rcn : RegularCoreNest ℰ B₀

private lemma CoreProps.monotone_indicator {ℰ : SymmetricDirichletForm m} (cp : CoreProps ℰ)
    {W : Set E} (hWo : IsOpen W) :
    ∃ φ : ℕ → C_c(E, ℝ), (∀ n, φ n ∈ cp.B₀) ∧ Monotone φ ∧
      (∀ n z, 0 ≤ φ n z ∧ φ n z ≤ W.indicator (fun _ ↦ (1 : ℝ)) z) ∧
      ∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 (W.indicator (fun _ ↦ (1 : ℝ)) z)) :=
  exists_monotone_tendsto_indicator_open (fun f _ hε ↦ cp.dense f _ hε)
    (fun g hg c hc ↦ cp.cut c hc g hg) (fun f hf g hg ↦ (cp.ops f hf g hg).2.2.2.1)
    cp.min1 cp.zero hWo

private structure RawPolarSet {ℰ : SymmetricDirichletForm m} (cp : CoreProps ℰ) where
  N₁ : Set E
  N₁_meas : MeasurableSet N₁
  N₁_polar : ℰ.IsPolarZero N₁
  iInter_sub : (⋂ k, cp.rcn.nest k) ⊆ N₁
  add_x : ∀ q (f g : cp.B₀) {x}, x ∉ N₁ →
    cp.rcn.sgMod q ⟨f.1 + g.1, (cp.ops _ f.2 _ g.2).1⟩ x =
      cp.rcn.sgMod q f x + cp.rcn.sgMod q g x
  smul_x : ∀ q (c : ℚ) (f : cp.B₀) {x}, x ∉ N₁ →
    cp.rcn.sgMod q ⟨(c : ℝ) • f.1, cp.smul c _ f.2⟩ x = (c : ℝ) * cp.rcn.sgMod q f x
  pos_x : ∀ q (f : cp.B₀) {x}, x ∉ N₁ → (∀ z, 0 ≤ f.1 z) → 0 ≤ cp.rcn.sgMod q f x
  subM_x : ∀ q (c : ℚ) (f : cp.B₀) {x}, x ∉ N₁ → 0 ≤ c →
    (∀ z, 0 ≤ f.1 z ∧ f.1 z ≤ (c : ℝ)) → cp.rcn.sgMod q f x ≤ (c : ℝ)

omit [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] in
private lemma exists_rawPolarSet {ℰ : SymmetricDirichletForm m} (cp : CoreProps ℰ) :
    Nonempty (RawPolarSet cp) := by
  have _ : Countable cp.B₀ := cp.count.to_subtype
  have h1 := isPolarZero_iInter_of_cap_lt ℰ cp.rcn.cap_nest_lt
  have h2 := isPolarZero_iUnion_countable ℰ fun p : {q : ℚ // 0 < q} × cp.B₀ × cp.B₀ ↦ by
    refine ℰ.isPolarZero_eq_of_ae_eq
      (cp.rcn.sgMod_qc p.1 ⟨p.2.1.1 + p.2.2.1, (cp.ops _ p.2.1.2 _ p.2.2.2).1⟩)
      (IsQuasiContinuous.add (cp.rcn.sgMod_qc p.1 p.2.1) (cp.rcn.sgMod_qc p.1 p.2.2)) ?_
    have hlp : toLpCc (m := m) (p.2.1.1 + p.2.2.1) = toLpCc p.2.1.1 + toLpCc p.2.2.1 :=
      Lp.ext (by
        filter_upwards [(memLp_two_of_cc (m := m) _).coeFn_toLp,
          (memLp_two_of_cc (m := m) _).coeFn_toLp, (memLp_two_of_cc (m := m) _).coeFn_toLp,
          Lp.coeFn_add (toLpCc (m := m) p.2.1.1) (toLpCc (m := m) p.2.2.1)] with x a b c d
        rw [a, d, Pi.add_apply, b, c]; rfl)
    filter_upwards [cp.rcn.sgMod_ae p.1 ⟨p.2.1.1 + p.2.2.1, (cp.ops _ p.2.1.2 _ p.2.2.2).1⟩,
      cp.rcn.sgMod_ae p.1 p.2.1, cp.rcn.sgMod_ae p.1 p.2.2,
      Lp.coeFn_add ((semigroup ℰ) (qToNN p.1) (toLpCc p.2.1.1))
        ((semigroup ℰ) (qToNN p.1) (toLpCc p.2.2.1))] with x a b c d
    rw [a, b, c]
    change ((semigroup ℰ) (qToNN p.1) (toLpCc (p.2.1.1 + p.2.2.1)) : E → ℝ) x = _
    rw [hlp, map_add, d, Pi.add_apply]
  have h3 := isPolarZero_iUnion_countable ℰ fun p : {q : ℚ // 0 < q} × ℚ × cp.B₀ ↦ by
    refine ℰ.isPolarZero_eq_of_ae_eq
      (cp.rcn.sgMod_qc p.1 ⟨(p.2.1 : ℝ) • p.2.2.1, cp.smul p.2.1 _ p.2.2.2⟩)
      (IsQuasiContinuous.smul (p.2.1 : ℝ) (cp.rcn.sgMod_qc p.1 p.2.2)) ?_
    have hlp : toLpCc (m := m) ((p.2.1 : ℝ) • p.2.2.1) = (p.2.1 : ℝ) • toLpCc p.2.2.1 :=
      Lp.ext (by
        filter_upwards [(memLp_two_of_cc (m := m) _).coeFn_toLp,
          (memLp_two_of_cc (m := m) _).coeFn_toLp,
          Lp.coeFn_smul (p.2.1 : ℝ) (toLpCc p.2.2.1)] with x a b d
        rw [a, d, Pi.smul_apply, smul_eq_mul, b]; rfl)
    filter_upwards [cp.rcn.sgMod_ae p.1 ⟨(p.2.1 : ℝ) • p.2.2.1, cp.smul p.2.1 _ p.2.2.2⟩,
      cp.rcn.sgMod_ae p.1 p.2.2, Lp.coeFn_smul (p.2.1 : ℝ)
        ((semigroup ℰ) (qToNN p.1) (toLpCc p.2.2.1))] with x a b d
    rw [a, b]
    change ((semigroup ℰ) (qToNN p.1) (toLpCc ((p.2.1 : ℝ) • p.2.2.1)) : E → ℝ) x = _
    rw [hlp, map_smul, d, Pi.smul_apply, smul_eq_mul]
  have h4 : ℰ.IsPolarZero (⋃ p : {q : ℚ // 0 < q} × cp.B₀,
      {x | (∀ z, 0 ≤ p.2.1 z) ∧ cp.rcn.sgMod p.1 p.2 x < 0}) :=
    isPolarZero_iUnion_countable ℰ fun ⟨q, f⟩ ↦ by
      by_cases hf : ∀ z, 0 ≤ f.1 z
      · have hsg0 := (semigroup_nonneg ℰ) (qToNN q) (f := toLpCc f.1) (by
          filter_upwards [(memLp_two_of_cc (m := m) f.1).coeFn_toLp] with x hx
          rw [hx]; exact hf x)
        exact (IsQuasiContinuous.isPolarZero_lt_of_ae_le (IsQuasiContinuous.const ℰ 0)
          (cp.rcn.sgMod_qc q f)
          (hsg0.trans_eq (cp.rcn.sgMod_ae q f).symm)).mono fun _ hx ↦ hx.2
      · rw [show {x | (∀ z, 0 ≤ f.1 z) ∧ cp.rcn.sgMod q f x < 0} = ∅ by ext; simp [hf]]
        exact isPolarZero_empty ℰ
  have h5 : ℰ.IsPolarZero (⋃ p : {q : ℚ // 0 < q} × ℚ × cp.B₀,
      {x | (0 ≤ p.2.1 ∧ ∀ z, 0 ≤ p.2.2.1 z ∧ p.2.2.1 z ≤ (p.2.1 : ℝ)) ∧
        (p.2.1 : ℝ) < cp.rcn.sgMod p.1 p.2.2 x}) :=
    isPolarZero_iUnion_countable ℰ fun ⟨q, c, f⟩ ↦ by
      by_cases hcf : 0 ≤ c ∧ ∀ z, 0 ≤ f.1 z ∧ f.1 z ≤ (c : ℝ)
      · have hle := ((semigroup_subMarkov ℰ) (qToNN q) (Rat.cast_nonneg.mpr hcf.1)
          (f := toLpCc f.1)
          (by filter_upwards [(memLp_two_of_cc (m := m) f.1).coeFn_toLp] with x hx
              rw [hx]; exact (hcf.2 x).1)
          (by filter_upwards [(memLp_two_of_cc (m := m) f.1).coeFn_toLp] with x hx
              rw [hx]; exact (hcf.2 x).2)).2
        exact (IsQuasiContinuous.isPolarZero_lt_of_ae_le (cp.rcn.sgMod_qc q f)
          (IsQuasiContinuous.const ℰ (c : ℝ))
          ((cp.rcn.sgMod_ae q f).trans_le hle)).mono fun _ hx ↦ hx.2
      · rw [show {x | (0 ≤ c ∧ ∀ z, 0 ≤ f.1 z ∧ f.1 z ≤ (c : ℝ)) ∧
            (c : ℝ) < cp.rcn.sgMod q f x} = ∅ by ext; simp [hcf]]
        exact isPolarZero_empty ℰ
  obtain ⟨N₁, hN₁_m, hsub, hN₁_p⟩ := (exists_borel_isPolarZero_superset ℰ) (isPolarZero_union ℰ
    (isPolarZero_union ℰ (isPolarZero_union ℰ (isPolarZero_union ℰ h1 h2) h3) h4) h5)
  exact ⟨⟨N₁, hN₁_m, hN₁_p, fun _ hx ↦ hsub (Or.inl (Or.inl (Or.inl (Or.inl hx)))),
    fun q f g {_} hx ↦ by
      by_contra h
      exact hx (hsub (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(q, f, g), h⟩)))))),
    fun q c f {_} hx ↦ by
      by_contra h
      exact hx (hsub (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(q, c, f), h⟩))))),
    fun q f {_} hx hf ↦ by
      by_contra h
      exact hx (hsub (Or.inl (Or.inr (mem_iUnion.mpr ⟨(q, f), hf, not_le.mp h⟩)))),
    fun q c f {_} hx hc hf ↦ by
      by_contra h
      exact hx (hsub (Or.inr (mem_iUnion.mpr ⟨(q, c, f), ⟨hc, hf⟩, not_le.mp h⟩)))⟩⟩

/-- Raw rational-time Borel Markov kernels `p0 q` on `(OnePoint E, borel (OnePoint E))` obtained
by Riesz–Markov–Kakutani extension from a countable regular core outside a Borel polar set `N₁`. -/
structure RawRationalKernel {ℰ : SymmetricDirichletForm m} (cp : CoreProps ℰ) where
  /-- Exceptional Borel polar set outside which `p0 q` represents `cp.rcn.sgMod q`. -/
  N₁ : Set E
  /-- Borel measurability of `N₁`. -/
  N₁_meas : MeasurableSet N₁
  /-- Zero capacity of `N₁`. -/
  N₁_polar : ℰ.IsPolarZero N₁
  /-- Containment of the nest intersection inside `N₁`. -/
  iInter_nest_sub : (⋂ k, cp.rcn.nest k) ⊆ N₁
  /-- Family of raw rational-time Borel kernels on `OnePoint E`. -/
  p0 : {q : ℚ // 0 < q} →
    @Kernel (OnePoint E) (OnePoint E) (borel (OnePoint E)) (borel (OnePoint E))
  /-- Each `p0 q` is a Markov kernel. -/
  isMarkov : ∀ q, @IsMarkovKernel (OnePoint E) (OnePoint E) (borel _) (borel _) (p0 q)
  /-- The cemetery point `OnePoint.infty` is absorbing. -/
  infty : ∀ q, p0 q OnePoint.infty = @Measure.dirac (OnePoint E) (borel _) OnePoint.infty
  /-- Every point of `N₁` is absorbing for `p0 q`. -/
  trap_N₁ : ∀ q x, x ∈ N₁ →
    p0 q (OnePoint.some x) = @Measure.dirac (OnePoint E) (borel _) (OnePoint.some x)
  /-- Integral against `p0 q (OnePoint.some x)` agrees with `cp.rcn.sgMod q` on `N₁ᶜ`. -/
  integral_core : ∀ q (f : cp.B₀) x, x ∉ N₁ →
    ∫ y, Option.elim y 0 (f.1 : E → ℝ) ∂(p0 q (OnePoint.some x)) = cp.rcn.sgMod q f x
  /-- Representation of `p0 q (OnePoint.some x) (OnePoint.some '' W)` as a monotone supremum
  along core approximations to `1_W`. -/
  open_eq_iSup : ∀ q (W : Set E), IsOpen W → ∀ (φ : ℕ → C_c(E, ℝ)) (hφB₀ : ∀ n, φ n ∈ cp.B₀),
    Monotone φ → (∀ n z, 0 ≤ φ n z ∧ φ n z ≤ W.indicator (fun _ ↦ (1 : ℝ)) z) →
    (∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 (W.indicator (fun _ ↦ (1 : ℝ)) z))) →
    ∀ x, x ∉ N₁ → p0 q (OnePoint.some x) (OnePoint.some '' W) =
      ⨆ n, ENNReal.ofReal (cp.rcn.sgMod q ⟨φ n, hφB₀ n⟩ x)

omit [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] in
/-- Simp lemma for the absorbing cemetery state of `RawRationalKernel.p0`. -/
@[simp] theorem RawRationalKernel.p0_infty {ℰ : SymmetricDirichletForm m} {cp : CoreProps ℰ}
    (rt : RawRationalKernel cp) (q : {q : ℚ // 0 < q}) :
    rt.p0 q OnePoint.infty = @Measure.dirac (OnePoint E) (borel _) OnePoint.infty :=
  rt.infty q

/-- Existence of raw rational-time Borel Markov kernels `p0 q` via the Riesz–Markov–Kakutani
representation theorem on `C_c(E, ℝ)`. -/
theorem exists_rawRationalKernel {ℰ : SymmetricDirichletForm m} (cp : CoreProps ℰ) :
    Nonempty (RawRationalKernel cp) := by
  classical
  obtain ⟨rps⟩ := exists_rawPolarSet cp
  have hsub_x : ∀ q (f g : cp.B₀) {x}, x ∉ rps.N₁ →
      cp.rcn.sgMod q ⟨f.1 - g.1, (cp.ops _ f.2 _ g.2).2.1⟩ x =
        cp.rcn.sgMod q f x - cp.rcn.sgMod q g x := fun q f g {_} hx ↦ by
    have hfg : (⟨f.1 - g.1, (cp.ops _ f.2 _ g.2).2.1⟩ : cp.B₀) =
        ⟨f.1 + ((-1 : ℚ) : ℝ) • g.1, (cp.ops _ f.2 _ (cp.smul (-1) _ g.2)).1⟩ := by
      ext z; simp [sub_eq_add_neg]
    rw [hfg, rps.add_x q f ⟨((-1 : ℚ) : ℝ) • g.1, cp.smul (-1) _ g.2⟩ hx,
      rps.smul_x q (-1) g hx]
    push_cast; ring
  have hdiff_x : ∀ q (f g : cp.B₀) {M : ℝ} {x}, x ∉ rps.N₁ → 0 ≤ M →
      (∀ z, |f.1 z - g.1 z| ≤ M) → |cp.rcn.sgMod q f x - cp.rcn.sgMod q g x| ≤ M := by
    intro q f g M x hx hM hfg; rw [← hsub_x q f g hx]
    let d : cp.B₀ := ⟨f.1 - g.1, (cp.ops _ f.2 _ g.2).2.1⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨c, hMc, hcMε⟩ := exists_rat_btwn (lt_add_of_pos_right M hε)
    let dp : cp.B₀ := ⟨d.1 ⊔ 0, (cp.ops _ d.2 _ cp.zero).2.2.2.1⟩
    let dn : cp.B₀ :=
      ⟨(0 - d.1) ⊔ 0, (cp.ops _ (cp.ops _ cp.zero _ d.2).2.1 _ cp.zero).2.2.2.1⟩
    let da : cp.B₀ := ⟨dp.1 + dn.1, (cp.ops _ dp.2 _ dn.2).1⟩
    have hd_eq : d = ⟨dp.1 - dn.1, (cp.ops _ dp.2 _ dn.2).2.1⟩ := by
      ext z; change d.1 z = max (d.1 z) 0 - max (0 - d.1 z) 0
      rcases le_total (d.1 z) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hsum := rps.subM_x q c da hx (by exact_mod_cast (hM.trans hMc.le)) fun z ↦ by
      have heq : da.1 z = |d.1 z| := by
        change max (d.1 z) 0 + max (0 - d.1 z) 0 = |d.1 z|
        rcases le_total (d.1 z) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      rw [heq]; exact ⟨abs_nonneg _, (hfg z).trans hMc.le⟩
    rw [rps.add_x q dp dn hx] at hsum
    have hfe : cp.rcn.sgMod q d x = cp.rcn.sgMod q dp x - cp.rcn.sgMod q dn x := by
      conv_lhs => rw [hd_eq]; exact hsub_x q dp dn hx
    rw [hfe, abs_le]
    have hp := rps.pos_x q dp hx fun _ ↦ le_sup_right
    have hn := rps.pos_x q dn hx fun _ ↦ le_sup_right
    exact ⟨by linarith, by linarith⟩
  choose approxCore happrox_mem happrox_lt using
    fun (g : C_c(E, ℝ)) (n : ℕ) ↦ cp.dense g (1 / ((n : ℝ) + 1)) (by positivity)
  have happrox_unif : ∀ (g : C_c(E, ℝ)) ε, 0 < ε →
      ∃ N, ∀ n ≥ N, ∀ z : E, |approxCore g n z - g z| < ε := fun g ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn z ↦ (happrox_lt g n z).trans ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)⟩
  let rawVal : {q : ℚ // 0 < q} → E → C_c(E, ℝ) → ℝ := fun q x g ↦
    limUnder atTop (fun n ↦ cp.rcn.sgMod q ⟨approxCore g n, happrox_mem g n⟩ x)
  have hrawVal_tend : ∀ (q : {q : ℚ // 0 < q}) {x : E} (_ : x ∉ rps.N₁) (g : C_c(E, ℝ))
      (f : ℕ → cp.B₀), (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ z : E, |(f n).1 z - g z| < ε) →
      Tendsto (fun n ↦ cp.rcn.sgMod q (f n) x) atTop (𝓝 (rawVal q x g)) := by
    intro q x hx g f hf
    have hcauchy :
        CauchySeq (fun n ↦ cp.rcn.sgMod q ⟨approxCore g n, happrox_mem g n⟩ x) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := happrox_unif g (ε / 4) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
      have := hdiff_x q ⟨approxCore g m, happrox_mem g m⟩ ⟨approxCore g n, happrox_mem g n⟩
        hx (by positivity : (0 : ℝ) ≤ ε / 2) fun z ↦ by
          have := abs_sub_le (approxCore g m z) (g z) (approxCore g n z)
          rw [abs_sub_comm (g z) (approxCore g n z)] at this
          linarith [hN m hm z, hN n hn z]
      linarith
    have ht0 := hcauchy.tendsto_limUnder; rw [Metric.tendsto_atTop] at ht0 ⊢; intro ε hε
    obtain ⟨N₁', hN₁'⟩ := ht0 (ε / 2) (half_pos hε)
    obtain ⟨N₂', hN₂'⟩ := hf (ε / 4) (by positivity)
    obtain ⟨N₃', hN₃'⟩ := happrox_unif g (ε / 4) (by positivity)
    refine ⟨max N₁' (max N₂' N₃'), fun n hn ↦ ?_⟩
    have hd := hdiff_x q (f n) ⟨approxCore g n, happrox_mem g n⟩ hx
      (by positivity : (0 : ℝ) ≤ ε / 2) fun z ↦ by
        have := abs_sub_le ((f n).1 z) (g z) (approxCore g n z)
        rw [abs_sub_comm (g z) (approxCore g n z)] at this
        linarith [hN₂' n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) z,
          hN₃' n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) z]
    have h0 := hN₁' n ((le_max_left _ _).trans hn); rw [Real.dist_eq] at h0 ⊢
    linarith [abs_sub_le (cp.rcn.sgMod q (f n) x)
      (cp.rcn.sgMod q ⟨approxCore g n, happrox_mem g n⟩ x) (rawVal q x g)]
  have hrawVal_core :
      ∀ q {x} (_ : x ∉ rps.N₁) (f : cp.B₀), rawVal q x f.1 = cp.rcn.sgMod q f x :=
    fun q {_} hx f ↦ tendsto_nhds_unique
      (hrawVal_tend q hx f.1 (fun _ ↦ f) fun ε hε ↦ ⟨0, fun _ _ z ↦ by simpa using hε⟩)
      tendsto_const_nhds
  let rawPLM : ∀ (q : {q : ℚ // 0 < q}) {x : E}, x ∉ rps.N₁ → (C_c(E, ℝ) →ₚ[ℝ] ℝ) :=
    fun q {x} hx ↦ PositiveLinearMap.mk₀
      { toFun := rawVal q x
        map_add' := fun g₁ g₂ ↦ by
          have ht1 := hrawVal_tend q hx g₁
            (fun n ↦ ⟨approxCore g₁ n, happrox_mem g₁ n⟩) (happrox_unif g₁)
          have ht2 := hrawVal_tend q hx g₂
            (fun n ↦ ⟨approxCore g₂ n, happrox_mem g₂ n⟩) (happrox_unif g₂)
          have ht12 := hrawVal_tend q hx (g₁ + g₂)
            (fun n ↦ ⟨approxCore g₁ n + approxCore g₂ n,
              (cp.ops _ (happrox_mem g₁ n) _ (happrox_mem g₂ n)).1⟩) fun ε hε ↦ by
              obtain ⟨N₁', h₁⟩ := happrox_unif g₁ (ε / 2) (half_pos hε)
              obtain ⟨N₂', h₂⟩ := happrox_unif g₂ (ε / 2) (half_pos hε)
              refine ⟨max N₁' N₂', fun n hn z ↦ ?_⟩
              change |(approxCore g₁ n z + approxCore g₂ n z) - (g₁ z + g₂ z)| < ε
              rw [show (approxCore g₁ n z + approxCore g₂ n z) - (g₁ z + g₂ z) =
                (approxCore g₁ n z - g₁ z) + (approxCore g₂ n z - g₂ z) by ring]
              linarith [abs_add_le (approxCore g₁ n z - g₁ z) (approxCore g₂ n z - g₂ z),
                h₁ n ((le_max_left _ _).trans hn) z, h₂ n ((le_max_right _ _).trans hn) z]
          rw [show (fun n ↦ cp.rcn.sgMod q ⟨approxCore g₁ n + approxCore g₂ n,
              (cp.ops _ (happrox_mem g₁ n) _ (happrox_mem g₂ n)).1⟩ x) =
              fun n ↦ cp.rcn.sgMod q ⟨approxCore g₁ n, happrox_mem g₁ n⟩ x +
                cp.rcn.sgMod q ⟨approxCore g₂ n, happrox_mem g₂ n⟩ x from
            funext fun n ↦ rps.add_x q ⟨approxCore g₁ n, happrox_mem g₁ n⟩
              ⟨approxCore g₂ n, happrox_mem g₂ n⟩ hx] at ht12
          exact tendsto_nhds_unique ht12 (ht1.add ht2)
        map_smul' := fun c g ↦ by
          obtain ⟨M, hM0, hMg⟩ := exists_bound_cc g
          choose rSeq hrSeq using fun n : ℕ ↦
            exists_rat_btwn (lt_add_of_pos_right c
              (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
          have hr_tend : Tendsto (fun n ↦ (rSeq n : ℝ)) atTop (𝓝 c) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := c))
              (by simpa only [add_zero] using
                (tendsto_const_nhds (x := c)).add tendsto_one_div_add_atTop_nhds_zero_nat)
              (fun n ↦ (hrSeq n).1.le) (fun n ↦ (hrSeq n).2.le)
          have ht_g := hrawVal_tend q hx g
            (fun n ↦ ⟨approxCore g n, happrox_mem g n⟩) (happrox_unif g)
          have ht_cg := hrawVal_tend q hx (c • g)
            (fun n ↦ ⟨(rSeq n : ℝ) • approxCore g n, cp.smul (rSeq n) _ (happrox_mem g n)⟩)
            fun ε hε ↦ by
              let K : ℝ := |c| + M + 2; have hKpos : 0 < K := by positivity
              obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / K)
              refine ⟨N, fun n hn z ↦ ?_⟩
              have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              have hinv : 1 / ((n : ℝ) + 1) < ε / K := (one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
              have hinv1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith
              have hr_abs : |(rSeq n : ℝ) - c| < 1 / ((n : ℝ) + 1) :=
                abs_lt.mpr ⟨by linarith [(hrSeq n).1], by linarith [(hrSeq n).2]⟩
              have hr_le : |(rSeq n : ℝ)| ≤ |c| + 1 := by
                have := abs_sub_le (rSeq n : ℝ) c 0; rw [sub_zero, sub_zero] at this; linarith
              change |(rSeq n : ℝ) * approxCore g n z - c * g z| < ε
              rw [show (rSeq n : ℝ) * approxCore g n z - c * g z =
                (rSeq n : ℝ) * (approxCore g n z - g z) + ((rSeq n : ℝ) - c) * g z by ring]
              have h1 := abs_add_le ((rSeq n : ℝ) * (approxCore g n z - g z))
                (((rSeq n : ℝ) - c) * g z)
              rw [abs_mul, abs_mul] at h1
              have h2 := mul_le_mul hr_le (happrox_lt g n z).le (abs_nonneg _) (by positivity)
              have h3 := mul_le_mul hr_abs.le (hMg z) (abs_nonneg _) (by positivity)
              have h5 : K * (1 / ((n : ℝ) + 1)) < ε :=
                (mul_lt_mul_of_pos_left hinv hKpos).trans_eq (by field_simp)
              dsimp [K] at h5; nlinarith [abs_nonneg c]
          rw [show (fun n ↦ cp.rcn.sgMod q ⟨(rSeq n : ℝ) • approxCore g n,
                cp.smul (rSeq n) _ (happrox_mem g n)⟩ x) =
              fun n ↦ (rSeq n : ℝ) * cp.rcn.sgMod q ⟨approxCore g n, happrox_mem g n⟩ x from
            funext fun n ↦ rps.smul_x q (rSeq n) ⟨approxCore g n, happrox_mem g n⟩ hx] at ht_cg
          simpa only [RingHom.id_apply, smul_eq_mul] using
            tendsto_nhds_unique ht_cg (hr_tend.mul ht_g) }
      fun g hg ↦ ge_of_tendsto' (hrawVal_tend q hx g
        (fun n ↦ ⟨approxCore g n ⊔ 0, (cp.ops _ (happrox_mem g n) _ cp.zero).2.2.2.1⟩)
        fun ε hε ↦ by
          obtain ⟨N, hN⟩ := happrox_unif g ε hε; refine ⟨N, fun n hn z ↦ ?_⟩
          have h1 := hN n hn z; change |max (approxCore g n z) 0 - g z| < ε
          rcases le_total (approxCore g n z) 0 with h | h
          · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg (hg z)]
            rw [abs_lt] at h1; linarith
          · rw [max_eq_left h]; exact h1) fun n ↦ rps.pos_x q _ hx fun _ ↦ le_sup_right
  let μ0 : ∀ (q : {q : ℚ // 0 < q}) {x : E}, x ∉ rps.N₁ → Measure E :=
    fun q {_} hx ↦ RealRMK.rieszMeasure (rawPLM q hx)
  have hμ0_open : ∀ q (W : Set E), IsOpen W → ∀ (φ : ℕ → C_c(E, ℝ)) (hφB₀ : ∀ n, φ n ∈ cp.B₀),
      Monotone φ → (∀ n z, 0 ≤ φ n z ∧ φ n z ≤ W.indicator (fun _ ↦ (1 : ℝ)) z) →
      (∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 (W.indicator (fun _ ↦ (1 : ℝ)) z))) →
      ∀ {x : E} (hx : x ∉ rps.N₁),
        μ0 q hx W = ⨆ n, ENNReal.ofReal (cp.rcn.sgMod q ⟨φ n, hφB₀ n⟩ x) := by
    intro q W hWo φ hφB₀ hφ_m hφ_b hφ_t x hx
    have _ : (μ0 q hx).Regular := RealRMK.regular_rieszMeasure (rawPLM q hx)
    have hfm : ∀ n, Measurable (fun a : E ↦ ENNReal.ofReal (φ n a)) := fun n ↦
      (φ n).continuous.measurable.ennreal_ofReal
    rw [← lintegral_indicator_one hWo.measurableSet]
    simp_rw [indicator_eq_iSup_ofReal hφ_b hφ_t]
    rw [lintegral_iSup hfm (fun _ _ hab z ↦ ENNReal.ofReal_le_ofReal (hφ_m hab z))]
    refine iSup_congr fun n ↦ ?_
    have hint : Integrable (fun a : E ↦ (φ n) a) (μ0 q hx) :=
      (φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun z ↦ (hφ_b n z).1),
      RealRMK.integral_rieszMeasure]
    exact congrArg ENNReal.ofReal (hrawVal_core q hx ⟨φ n, hφB₀ n⟩)
  have hμ0_univ_le : ∀ q {x : E} (hx : x ∉ rps.N₁), μ0 q hx Set.univ ≤ 1 := fun q {x} hx ↦ by
    obtain ⟨φ, hφB₀, hφ_m, hφ_b, hφ_t⟩ := cp.monotone_indicator isOpen_univ
    rw [hμ0_open q Set.univ isOpen_univ φ hφB₀ hφ_m hφ_b hφ_t hx]
    exact iSup_le fun n ↦ by
      have h1 : cp.rcn.sgMod q ⟨φ n, hφB₀ n⟩ x ≤ ((1 : ℚ) : ℝ) :=
        rps.subM_x q 1 ⟨φ n, hφB₀ n⟩ hx zero_le_one fun z ↦ by
          have hb := hφ_b n z; simp only [indicator_univ] at hb; simpa using hb
      simpa using ENNReal.ofReal_le_ofReal h1
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let rawMeas : {q : ℚ // 0 < q} → OnePoint E → Measure (OnePoint E) := fun q y ↦
    Option.elim y (Measure.dirac OnePoint.infty) fun x ↦
      if hx : x ∈ rps.N₁ then Measure.dirac (OnePoint.some x)
      else (μ0 q hx).map OnePoint.some + (1 - μ0 q hx Set.univ) • Measure.dirac OnePoint.infty
  have hrawMeas_prob : ∀ q y, IsProbabilityMeasure (rawMeas q y) := fun q y ↦ ⟨by
    cases y with
    | infty => simp [rawMeas, option_elim_infty]
    | coe x =>
      change (if hx : x ∈ rps.N₁ then Measure.dirac (OnePoint.some x) else _) Set.univ = 1
      split_ifs with hx
      · simp
      · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
        rw [Measure.map_apply (measurable_onePoint_some (E := E)) MeasurableSet.univ,
          preimage_univ]
        exact add_tsub_cancel_of_le (hμ0_univ_le q hx)⟩
  have hmeas_open_E : ∀ q (W : Set E), IsOpen W →
      Measurable (fun x : E ↦ if hx : x ∈ rps.N₁ then (0 : ℝ≥0∞) else μ0 q hx W) := by
    intro q W hWo; obtain ⟨φ, hφB₀, hφ_m, hφ_b, hφ_t⟩ := cp.monotone_indicator hWo
    rw [show (fun x : E ↦ if hx : x ∈ rps.N₁ then (0 : ℝ≥0∞) else μ0 q hx W) =
        fun x ↦ ⨆ n, ENNReal.ofReal
          (if x ∈ rps.N₁ then 0 else cp.rcn.sgMod q ⟨φ n, hφB₀ n⟩ x) by
      ext x; split_ifs with hx <;> [simp; exact hμ0_open q W hWo φ hφB₀ hφ_m hφ_b hφ_t hx]]
    exact Measurable.iSup fun n ↦ Measurable.ennreal_ofReal
      (measurable_of_continuousOn_nest cp.rcn.isOpen_nest rps.N₁_meas rps.iInter_sub
        (fun k ↦ continuousOn_comp_onePoint_coe (cp.rcn.continuousOn_sgMod k q ⟨φ n, hφB₀ n⟩))
        (fun _ hx ↦ by simp [hx]) (fun _ hx ↦ by simp [hx]))
  have hrawMeas_meas : ∀ q, Measurable (rawMeas q) := fun q ↦
    Measure.measurable_of_measurable_coe _ fun A hA ↦
      MeasurableSpace.induction_on_inter (s := {U : Set (OnePoint E) | IsOpen U})
        (C := fun s _ ↦ Measurable (fun y ↦ rawMeas q y s)) rfl isPiSystem_isOpen
        (by simpa only [measure_empty] using
          (measurable_const : Measurable fun _ : OnePoint E ↦ (0 : ℝ≥0∞)))
        (fun U hUo ↦ by
          have hUo' : IsOpen U := hUo
          have hW_o : IsOpen (OnePoint.some ⁻¹' U) := hUo'.preimage OnePoint.continuous_coe
          rw [show (fun y : OnePoint E ↦ rawMeas q y U) = fun y ↦
            Option.elim y (rawMeas q OnePoint.infty U)
              (fun x ↦ rawMeas q (OnePoint.some x) U) by
            ext y; cases y <;> rfl]
          refine measurable_option_elim _ ?_
          rw [show (fun x : E ↦ rawMeas q (OnePoint.some x) U) =
              fun x ↦ if x ∈ rps.N₁ then (OnePoint.some ⁻¹' U).indicator 1 x
                else (if hx : x ∈ rps.N₁ then 0 else μ0 q hx (OnePoint.some ⁻¹' U)) +
                  (if (OnePoint.infty : OnePoint E) ∈ U then
                    1 - (if hx : x ∈ rps.N₁ then 0 else μ0 q hx Set.univ) else 0) by
            ext x; by_cases hx : x ∈ rps.N₁
            · simp only [rawMeas, option_elim_some, hx, ↓reduceDIte, ↓reduceIte,
                Measure.dirac_apply' _ hUo'.measurableSet]
              by_cases hxU : (OnePoint.some x : OnePoint E) ∈ U <;> simp [hxU]
            · simp only [rawMeas, option_elim_some, hx, ↓reduceDIte, ↓reduceIte, FunLike.coe_add,
                FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Measure.map_apply (measurable_onePoint_some (E := E)) hUo'.measurableSet,
                Measure.dirac_apply' _ hUo'.measurableSet]
              by_cases hinf : (OnePoint.infty : OnePoint E) ∈ U <;> simp [hinf]]
          refine Measurable.ite rps.N₁_meas (measurable_const.indicator hW_o.measurableSet)
            ((hmeas_open_E q _ hW_o).add ?_)
          split_ifs <;> [exact measurable_const.sub (hmeas_open_E q Set.univ isOpen_univ);
            exact measurable_const])
        (fun s hs ih ↦ by
          rw [show (fun y : OnePoint E ↦ rawMeas q y sᶜ) = fun y ↦ 1 - rawMeas q y s by
            ext y; have _ := hrawMeas_prob q y
            rw [measure_compl hs (measure_ne_top _ _), measure_univ]]
          exact measurable_const.sub ih)
        (fun f hdisj hfm ih ↦ by
          rw [show (fun y : OnePoint E ↦ rawMeas q y (⋃ n, f n)) =
              fun y ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, rawMeas q y (f n) by
            ext y; rw [measure_iUnion hdisj hfm, ENNReal.tsum_eq_iSup_nat]]
          exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun n _ ↦ ih n) A hA
  let p0 : {q : ℚ // 0 < q} → Kernel (OnePoint E) (OnePoint E) :=
    fun q ↦ ⟨rawMeas q, hrawMeas_meas q⟩
  refine ⟨⟨rps.N₁, rps.N₁_meas, rps.N₁_polar, rps.iInter_sub, p0,
    fun q ↦ ⟨fun y ↦ hrawMeas_prob q y⟩, fun _ ↦ rfl,
    fun q x hx ↦ by simp [p0, rawMeas, option_elim_some, hx], ?_, ?_⟩⟩
  · intro q f x hx
    have _ : (μ0 q hx).Regular := RealRMK.regular_rieszMeasure (rawPLM q hx)
    have _ : IsFiniteMeasure ((μ0 q hx).map OnePoint.some) := ⟨by
      rw [Measure.map_apply (measurable_onePoint_some (E := E)) MeasurableSet.univ, preimage_univ]
      exact lt_of_le_of_lt (hμ0_univ_le q hx) ENNReal.one_lt_top⟩
    have _ : IsFiniteMeasure ((1 - μ0 q hx Set.univ) •
        (Measure.dirac (OnePoint.infty : OnePoint E))) := ⟨by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top⟩
    rw [show p0 q (OnePoint.some x) = (μ0 q hx).map OnePoint.some +
        (1 - μ0 q hx Set.univ) • Measure.dirac OnePoint.infty by
          simp [p0, rawMeas, option_elim_some, hx],
      integral_add_measure (integrable_option_elim_cc _ f.1) (integrable_option_elim_cc _ f.1),
      integral_smul_measure, integral_dirac, option_elim_infty, smul_zero, add_zero,
      integral_map (measurable_onePoint_some (E := E)).aemeasurable
        (by rw [show (fun y : OnePoint E ↦ Option.elim y 0 (f.1 : E → ℝ)) =
                onePointExtendCc f.1 by
              ext y; exact (onePointExtendCc_eq_option_elim f.1 y).symm]
            exact (onePointExtendCc f.1).continuous.aestronglyMeasurable)]
    simp only [option_elim_some]; rw [RealRMK.integral_rieszMeasure]
    exact hrawVal_core q hx f
  · intro q W hWo φ hφB₀ hφ_m hφ_b hφ_t x hx
    have hnot_inf : (OnePoint.infty : OnePoint E) ∉ OnePoint.some '' W := fun ⟨z, _, hz⟩ ↦
      OnePoint.coe_ne_infty z hz
    rw [show p0 q (OnePoint.some x) = (μ0 q hx).map OnePoint.some +
        (1 - μ0 q hx Set.univ) • Measure.dirac OnePoint.infty by
          simp [p0, rawMeas, option_elim_some, hx]]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_onePoint_some (E := E))
        ((measurableSet_onePoint_some_image_iff (E := E)).mpr hWo.measurableSet),
      Measure.dirac_apply' _
        ((measurableSet_onePoint_some_image_iff (E := E)).mpr hWo.measurableSet),
      indicator_of_notMem hnot_inf, mul_zero, add_zero]
    rw [show OnePoint.some ⁻¹' (OnePoint.some '' W) = W from
      Set.preimage_image_eq W (Option.some_injective E)]
    exact hμ0_open q W hWo φ hφB₀ hφ_m hφ_b hφ_t hx

/-- Quasi-everywhere domination of `p0 q (OnePoint.some x) (OnePoint.some '' W)` by any
quasi-continuous modification of `T_q e_W`. -/
theorem p0_open_le_equilibriumPotential_qe {ℰ : SymmetricDirichletForm m}
    {cp : CoreProps ℰ} (rt : RawRationalKernel cp) (q : {q : ℚ // 0 < q})
    {W : Set E} (hWo : IsOpen W) (hW : ℰ.openCap W < ⊤) {u_tilde : E → ℝ}
    (hu_qc : ℰ.IsQuasiContinuous u_tilde)
    (hu_ae : u_tilde =ᵐ[m] ((semigroup ℰ) (qToNN q)
      (ℰ.equilibriumPotential hW : Lp ℝ 2 m) : E → ℝ)) :
    ℰ.IsPolarZero {x : E |
      ENNReal.ofReal (u_tilde x) < rt.p0 q (OnePoint.some x) (OnePoint.some '' W)} := by
  obtain ⟨φ, hφB₀, hφ_m, hφ_b, hφ_t⟩ := cp.monotone_indicator hWo
  obtain ⟨h0, _, hW1⟩ := ℰ.equilibriumPotential_ae_properties hW
  have hpol_n : ∀ n, ℰ.IsPolarZero {x | u_tilde x < cp.rcn.sgMod q ⟨φ n, hφB₀ n⟩ x} := fun n ↦
    IsQuasiContinuous.isPolarZero_lt_of_ae_le (cp.rcn.sgMod_qc q ⟨φ n, hφB₀ n⟩) hu_qc
      ((cp.rcn.sgMod_ae q ⟨φ n, hφB₀ n⟩).trans_le (((semigroup_mono ℰ) _ (by
        filter_upwards [(memLp_two_of_cc (m := m) (φ n)).coeFn_toLp, h0, hW1] with x hx hx0 hxW
        rw [hx]; by_cases hmem : x ∈ W
        · have hle := (hφ_b n x).2; simp only [indicator_of_mem hmem] at hle; rwa [hxW hmem]
        · have hle := (hφ_b n x).2; simp only [indicator_of_notMem hmem] at hle
          exact hle.trans hx0)).trans_eq hu_ae.symm))
  refine (isPolarZero_union ℰ rt.N₁_polar
    (isPolarZero_iUnion_countable ℰ hpol_n)).mono fun x hx ↦ ?_
  by_contra hnot
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt] at hnot
  have hle : rt.p0 q (OnePoint.some x) (OnePoint.some '' W) ≤ ENNReal.ofReal (u_tilde x) := by
    rw [rt.open_eq_iSup q W hWo φ hφB₀ hφ_m hφ_b hφ_t x hnot.1]
    exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hnot.2 n)
  exact (not_lt_of_ge hle) hx

/-- For any polar set `B`, the raw kernel `p0 q` assigns zero mass to `OnePoint.some '' B` for
quasi-every starting point `x ∈ E`. -/
theorem p0_polar_invariant_qe {ℰ : SymmetricDirichletForm m} (hReg : ℰ.IsRegular)
    {cp : CoreProps ℰ} (rt : RawRationalKernel cp) (q : {q : ℚ // 0 < q})
    {B : Set E} (hBp : ℰ.IsPolarZero B) :
    ℰ.IsPolarZero {x : E | rt.p0 q (OnePoint.some x) (OnePoint.some '' B) ≠ 0} := by
  choose W hWo hBW hWcap using fun k : ℕ ↦ (exists_open_superset_cap_lt_of_isPolarZero ℰ) hBp
    (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < (8 : ℝ≥0∞)⁻¹) k)
  have hWoc : ∀ k, ℰ.openCap (W k) < ⊤ := fun k ↦ by
    rw [← ℰ.cap_eq_openCap (hWo k)]
    exact (hWcap k).trans_le (le_of_lt (ENNReal.pow_lt_top (by norm_num)))
  let u : ℕ → ℰ.domain := fun k ↦
    ⟨(semigroup ℰ) (qToNN q) (ℰ.equilibriumPotential (hWoc k) : Lp ℝ 2 m),
      (semigroup_mem_domain ℰ) _ _⟩
  choose u_tilde hu_qc hu_ae using fun k ↦ ℰ.exists_quasiContinuous_modification hReg (u k)
  have htend_pol := isPolarZero_not_tendsto_zero_of_innerOne_le ℰ hu_qc hu_ae fun k ↦
    ((innerOne_semigroup_le ℰ) _ _).trans <| by
      rw [ℰ.equilibriumPotential_innerOne, ← ℰ.cap_eq_openCap (hWo k)]
      simpa only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div] using
        ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num)) (hWcap k).le
  refine (isPolarZero_union ℰ htend_pol (isPolarZero_iUnion_countable ℰ fun k ↦
    p0_open_le_equilibriumPotential_qe rt q (hWo k) (hWoc k) (hu_qc k) (hu_ae k))).mono
      fun x hx ↦ ?_
  by_contra hnot
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt, not_not] at hnot
  apply hx; refine le_antisymm ?_ bot_le
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnot.1
  simp only [Function.comp_def, ENNReal.ofReal_zero] at ht
  exact ge_of_tendsto' ht fun k ↦ (measure_mono (image_mono (hBW k))).trans (hnot.2 k)

/-- `m`-symmetry of the raw rational-time Markov kernel `p0 q` on nonnegative Borel functions. -/
theorem p0_symmetric {ℰ : SymmetricDirichletForm m}
    {cp : CoreProps ℰ} (rt : RawRationalKernel cp) (q : {q : ℚ // 0 < q})
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x : E, f x * ∫⁻ y : OnePoint E, Option.elim y 0 g ∂(rt.p0 q (OnePoint.some x)) ∂m =
      ∫⁻ x : E, g x * ∫⁻ y : OnePoint E, Option.elim y 0 f ∂(rt.p0 q (OnePoint.some x)) ∂m := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have _ : ∀ q', IsMarkovKernel (rt.p0 q') := rt.isMarkov
  let K : (E → ℝ≥0∞) → E → ℝ≥0∞ := fun u x ↦
    ∫⁻ y : OnePoint E, Option.elim y 0 u ∂(rt.p0 q (OnePoint.some x))
  have hK_meas : ∀ {u : E → ℝ≥0∞}, Measurable u → Measurable (K u) := fun hu ↦
    (Measure.measurable_lintegral (measurable_option_elim 0 hu)).comp
      ((rt.p0 q).measurable.comp (measurable_onePoint_some (E := E)))
  have hK_add : ∀ {u₁ u₂ : E → ℝ≥0∞}, Measurable u₁ → ∀ x, K (u₁ + u₂) x = K u₁ x + K u₂ x :=
    fun {u₁ u₂} hu₁ x ↦ by
      have hopt : (fun y : OnePoint E ↦ Option.elim y 0 (u₁ + u₂)) =
          fun y ↦ Option.elim y 0 u₁ + Option.elim y 0 u₂ := by
        ext y; cases y <;> simp [option_elim_infty, option_elim_some]
      dsimp only [K]; rw [hopt]; exact lintegral_add_left (measurable_option_elim 0 hu₁) _
  have hK_iSup : ∀ {u : ℕ → E → ℝ≥0∞}, (∀ n, Measurable (u n)) → Monotone u →
      ∀ x, K (fun z ↦ ⨆ n, u n z) x = ⨆ n, K (u n) x := fun {u} hm hmo x ↦ by
    have hopt : (fun y : OnePoint E ↦ Option.elim y 0 (fun z ↦ ⨆ n, u n z)) =
        fun y ↦ ⨆ n, Option.elim y 0 (u n) := by
      ext y; cases y <;> simp [option_elim_infty, option_elim_some]
    dsimp only [K]; rw [hopt]
    exact lintegral_iSup (fun n ↦ measurable_option_elim 0 (hm n))
      (fun _ _ hab y ↦ by cases y with | infty => exact le_rfl | coe z => exact hmo hab z)
  have hK_ind : ∀ {S : Set E}, MeasurableSet S → ∀ (c : ℝ≥0∞) x,
      K (S.indicator fun _ ↦ c) x = c * rt.p0 q (OnePoint.some x) (OnePoint.some '' S) :=
    fun hSm c x ↦ lintegral_option_elim_indicator _ hSm c
  have hkp_m : ∀ {A : Set E}, MeasurableSet A →
      Measurable (fun x : E ↦ rt.p0 q (OnePoint.some x) (OnePoint.some '' A)) := fun hAm ↦
    (Kernel.measurable_coe (rt.p0 q)
      ((measurableSet_onePoint_some_image_iff (E := E)).mpr hAm)).comp
      (measurable_onePoint_some (E := E))
  have hcore_eval : ∀ (u v : cp.B₀), (∀ z, 0 ≤ u.1 z) → (∀ z, 0 ≤ v.1 z) →
      ∫⁻ x : E, ENNReal.ofReal (u.1 x) * K (fun z ↦ ENNReal.ofReal (v.1 z)) x ∂m =
      ENNReal.ofReal ⟪toLpCc (m := m) u.1, (semigroup ℰ) (qToNN q) (toLpCc v.1)⟫_ℝ := by
    intro u v hu0 hv0
    have hcongr :
        (fun x : E ↦ ENNReal.ofReal (u.1 x) * K (fun z ↦ ENNReal.ofReal (v.1 z)) x) =ᵐ[m]
        fun x : E ↦
          ENNReal.ofReal (u.1 x * ((semigroup ℰ) (qToNN q) (toLpCc v.1) : E → ℝ) x) := by
      filter_upwards [ae_notMem_of_isPolarZero ℰ rt.N₁_polar, cp.rcn.sgMod_ae q v] with x hxN hxv
      have hv_eq : (fun y : OnePoint E ↦ Option.elim y 0 (fun z ↦ ENNReal.ofReal (v.1 z))) =
          fun y : OnePoint E ↦ ENNReal.ofReal (Option.elim y 0 (v.1 : E → ℝ)) := by
        ext y; cases y <;> simp [option_elim_infty, option_elim_some]
      simp only [K, hv_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_option_elim_cc _ v.1)
        (Eventually.of_forall fun y ↦ by
          cases y with | infty => exact le_rfl | coe z => exact hv0 z),
        rt.integral_core q v x hxN, ← ENNReal.ofReal_mul (hu0 x), hxv]
    have hint_uv : Integrable
        (fun a : E ↦ u.1 a * ((semigroup ℰ) (qToNN q) (toLpCc v.1) : E → ℝ) a) m :=
      (memLp_two_of_cc (m := m) u.1).integrable_mul (Lp.memLp _)
    rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_uv
      (by have hsg0 := (semigroup_nonneg ℰ) (qToNN q) (f := toLpCc v.1) (by
            filter_upwards [(memLp_two_of_cc (m := m) v.1).coeFn_toLp] with x hx
            rw [hx]; exact hv0 x)
          filter_upwards [hsg0] with x hx; exact mul_nonneg (hu0 x) hx), L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [(memLp_two_of_cc (m := m) u.1).coeFn_toLp] with x hx
    rw [show (toLpCc (m := m) u.1 : E → ℝ) x = u.1 x from hx, RCLike.inner_apply,
      conj_trivial, mul_comm]
  have hopen_eq : ∀ (U V : Set E), IsOpen U → IsOpen V → ∀ (φ ψ : ℕ → C_c(E, ℝ)),
      Monotone φ → Monotone ψ →
      (∀ n z, 0 ≤ φ n z ∧ φ n z ≤ U.indicator (fun _ ↦ (1 : ℝ)) z) →
      (∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 (U.indicator (fun _ ↦ (1 : ℝ)) z))) →
      (∀ n z, 0 ≤ ψ n z ∧ ψ n z ≤ V.indicator (fun _ ↦ (1 : ℝ)) z) →
      (∀ z, Tendsto (fun n ↦ ψ n z) atTop (𝓝 (V.indicator (fun _ ↦ (1 : ℝ)) z))) →
      ∫⁻ x in U, rt.p0 q (OnePoint.some x) (OnePoint.some '' V) ∂m =
        ⨆ n, ⨆ k, ∫⁻ x : E,
          ENNReal.ofReal (φ n x) * K (fun z ↦ ENNReal.ofReal (ψ k z)) x ∂m := by
    intro U V hUo hVo φ ψ hφ_m hψ_m hφ_b hφ_t hψ_b hψ_t
    have hmφ : ∀ n, Measurable (fun x : E ↦ ENNReal.ofReal (φ n x)) :=
      fun n ↦ (φ n).continuous.measurable.ennreal_ofReal
    have hmψ : ∀ k, Measurable (fun z : E ↦ ENNReal.ofReal (ψ k z)) :=
      fun k ↦ (ψ k).continuous.measurable.ennreal_ofReal
    have hstep : ∀ x : E, rt.p0 q (OnePoint.some x) (OnePoint.some '' V) =
        ⨆ k, K (fun z ↦ ENNReal.ofReal (ψ k z)) x := fun x ↦ by
      rw [← hK_iSup (u := fun k z ↦ ENNReal.ofReal (ψ k z)) hmψ
        (fun _ _ hab z ↦ ENNReal.ofReal_le_ofReal (hψ_m hab z))]
      simp_rw [← indicator_eq_iSup_ofReal hψ_b hψ_t]
      have h1V : (fun z : E ↦ V.indicator (1 : E → ℝ≥0∞) z) = V.indicator (fun _ ↦ 1) := by
        ext z; by_cases hz : z ∈ V <;> simp [hz]
      rw [h1V, hK_ind hVo.measurableSet 1 x, one_mul]
    rw [← lintegral_indicator hUo.measurableSet]
    calc ∫⁻ x, U.indicator (fun x ↦ rt.p0 q (OnePoint.some x) (OnePoint.some '' V)) x ∂m
        = ∫⁻ x, ⨆ n, ENNReal.ofReal (φ n x) *
            rt.p0 q (OnePoint.some x) (OnePoint.some '' V) ∂m :=
          lintegral_congr fun x ↦ by
            rw [← ENNReal.iSup_mul, ← indicator_eq_iSup_ofReal hφ_b hφ_t x]
            by_cases hx : x ∈ U <;> simp [hx]
      _ = ⨆ n, ∫⁻ x, ENNReal.ofReal (φ n x) *
            rt.p0 q (OnePoint.some x) (OnePoint.some '' V) ∂m :=
          lintegral_iSup (f := fun n x ↦ ENNReal.ofReal (φ n x) *
              rt.p0 q (OnePoint.some x) (OnePoint.some '' V))
            (fun n ↦ (hmφ n).mul (hkp_m hVo.measurableSet))
            (fun _ _ hab x ↦ mul_le_mul' (ENNReal.ofReal_le_ofReal (hφ_m hab x)) le_rfl)
      _ = ⨆ n, ⨆ k, ∫⁻ x,
            ENNReal.ofReal (φ n x) * K (fun z ↦ ENNReal.ofReal (ψ k z)) x ∂m := by
          refine iSup_congr fun n ↦ ?_; simp_rw [hstep, ENNReal.mul_iSup]
          exact lintegral_iSup (f := fun k x ↦ ENNReal.ofReal (φ n x) *
              K (fun z ↦ ENNReal.ofReal (ψ k z)) x) (fun k ↦ (hmφ n).mul (hK_meas (hmψ k)))
            (fun _ _ hab x ↦ mul_le_mul' le_rfl (lintegral_mono fun y ↦ by
              cases y with
              | infty => exact le_rfl
              | coe z => exact ENNReal.ofReal_le_ofReal (hψ_m hab z)))
  have hopen_symm : ∀ U V : Set E, IsOpen U → IsOpen V →
      ∫⁻ x in U, rt.p0 q (OnePoint.some x) (OnePoint.some '' V) ∂m =
        ∫⁻ x in V, rt.p0 q (OnePoint.some x) (OnePoint.some '' U) ∂m := fun U V hUo hVo ↦ by
    obtain ⟨φ, hφB₀, hφ_m, hφ_b, hφ_t⟩ := cp.monotone_indicator hUo
    obtain ⟨ψ, hψB₀, hψ_m, hψ_b, hψ_t⟩ := cp.monotone_indicator hVo
    rw [hopen_eq U V hUo hVo φ ψ hφ_m hψ_m hφ_b hφ_t hψ_b hψ_t,
      hopen_eq V U hVo hUo ψ φ hψ_m hφ_m hψ_b hψ_t hφ_b hφ_t, iSup_comm]
    refine iSup_congr fun k ↦ iSup_congr fun n ↦ ?_
    rw [hcore_eval ⟨φ n, hφB₀ n⟩ ⟨ψ k, hψB₀ k⟩ (fun z ↦ (hφ_b n z).1) (fun z ↦ (hψ_b k z).1),
      hcore_eval ⟨ψ k, hψB₀ k⟩ ⟨φ n, hφB₀ n⟩ (fun z ↦ (hψ_b k z).1) (fun z ↦ (hφ_b n z).1),
      real_inner_comm, (semigroup_symm ℰ)]
  obtain ⟨Kseq, hKc, hKsub, hKuniv⟩ := exists_compact_exhaustion (E := E)
  have hUex_ext : ∀ (A : Set E), MeasurableSet A →
      (∀ U, IsOpen U → ∫⁻ x in U, rt.p0 q (OnePoint.some x) (OnePoint.some '' A) ∂m =
        ∫⁻ x in A, rt.p0 q (OnePoint.some x) (OnePoint.some '' U) ∂m) →
      ∀ B, MeasurableSet B →
        ∫⁻ x in B, rt.p0 q (OnePoint.some x) (OnePoint.some '' A) ∂m =
          ∫⁻ x in A, rt.p0 q (OnePoint.some x) (OnePoint.some '' B) ∂m := by
    intro A hAm hopen B hBm
    let ν₁ : Measure E := m.withDensity fun x ↦ rt.p0 q (OnePoint.some x) (OnePoint.some '' A)
    let ν₂ : Measure E := Measure.ofMeasurable
      (fun S _ ↦ ∫⁻ x in A, rt.p0 q (OnePoint.some x) (OnePoint.some '' S) ∂m)
      (by simp only [image_empty, measure_empty, lintegral_zero]) (fun s hsm hdisj ↦ by
        have hdisj' : Pairwise (Function.onFun Disjoint fun n ↦ OnePoint.some '' s n) :=
          fun _ _ hij ↦ (hdisj hij).image (Option.some_injective E).injOn
            (subset_univ _) (subset_univ _)
        have hsm' : ∀ n, MeasurableSet (OnePoint.some '' s n) :=
          fun n ↦ (measurableSet_onePoint_some_image_iff (E := E)).mpr (hsm n)
        simp_rw [image_iUnion, measure_iUnion hdisj' hsm']
        exact lintegral_tsum fun n ↦ (hkp_m (hsm n)).aemeasurable)
    have hν_eq : ν₁ = ν₂ := Measure.ext_of_generateFrom_of_iUnion {U : Set E | IsOpen U}
      (fun n ↦ interior (Kseq (n + 1))) BorelSpace.measurable_eq isPiSystem_isOpen
      (eq_univ_of_subset (iUnion_mono fun n ↦ hKsub n) hKuniv) (fun _ ↦ isOpen_interior)
      (fun n ↦ by
        rw [withDensity_apply _ isOpen_interior.measurableSet]
        refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono_ae
          (f := fun x ↦ rt.p0 q (OnePoint.some x) (OnePoint.some '' A)) (g := fun _ ↦ 1)
          aemeasurable_const (Eventually.of_forall fun _ _ ↦ prob_le_one)) ?_)
        simpa only [setLIntegral_one] using
          lt_of_le_of_lt (measure_mono interior_subset) (hKc (n + 1)).measure_lt_top)
      fun U hUo ↦ by
        rw [withDensity_apply _ hUo.measurableSet,
          Measure.ofMeasurable_apply _ hUo.measurableSet]
        exact hopen U hUo
    have := congrArg (fun μ : Measure E ↦ μ B) hν_eq
    rwa [withDensity_apply _ hBm, Measure.ofMeasurable_apply _ hBm] at this
  have hset_symm : ∀ A B, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, rt.p0 q (OnePoint.some x) (OnePoint.some '' B) ∂m =
        ∫⁻ x in B, rt.p0 q (OnePoint.some x) (OnePoint.some '' A) ∂m := fun A B hAm hBm ↦
    (hUex_ext A hAm (fun V hVo ↦ (hUex_ext V hVo.measurableSet
      (fun U hUo ↦ hopen_symm U V hUo hVo) A hAm).symm) B hBm).symm
  have hind_symm : ∀ {w : E → ℝ≥0∞}, Measurable w →
      (∀ (c : ℝ≥0∞) (A : Set E), MeasurableSet A →
        ∫⁻ x, w x * K (A.indicator fun _ ↦ c) x ∂m =
          ∫⁻ x, A.indicator (fun _ ↦ c) x * K w x ∂m) →
      ∀ {v : E → ℝ≥0∞}, Measurable v →
        ∫⁻ x, w x * K v x ∂m = ∫⁻ x, v x * K w x ∂m := fun {w} hw hbase {v} hv ↦
    Measurable.ennreal_induction (motive := fun v ↦
      ∫⁻ x, w x * K v x ∂m = ∫⁻ x, v x * K w x ∂m) hbase
      (fun v₁ v₂ _ hv₁ _ ih1 ih2 ↦ by
        simp_rw [hK_add hv₁, mul_add, Pi.add_apply, add_mul]
        rw [lintegral_add_left (f := fun x ↦ w x * K v₁ x) (hw.mul (hK_meas hv₁)),
          lintegral_add_left (f := fun x ↦ v₁ x * K w x) (hv₁.mul (hK_meas hw)), ih1, ih2])
      (fun s hsm hsmo ih ↦ by
        simp_rw [hK_iSup hsm hsmo, ENNReal.mul_iSup, ENNReal.iSup_mul]
        rw [lintegral_iSup (f := fun n x ↦ w x * K (s n) x) (fun n ↦ hw.mul (hK_meas (hsm n)))
            (fun _ _ hab x ↦ mul_le_mul' le_rfl (lintegral_mono fun y ↦ by
              cases y with | infty => exact le_rfl | coe z => exact hsmo hab z)),
          lintegral_iSup (f := fun n x ↦ s n x * K w x) (fun n ↦ (hsm n).mul (hK_meas hw))
            (fun _ _ hab x ↦ mul_le_mul' (hsmo hab x) le_rfl)]
        exact iSup_congr ih) hv
  exact hind_symm hf (fun c B hBm ↦
    (hind_symm (measurable_const.indicator hBm) (fun c' A hAm ↦ by
      simp_rw [hK_ind hAm c', hK_ind hBm c]
      rw [show (fun x ↦ B.indicator (fun _ ↦ c) x *
              (c' * rt.p0 q (OnePoint.some x) (OnePoint.some '' A))) =
            B.indicator (fun x ↦ (c * c') * rt.p0 q (OnePoint.some x) (OnePoint.some '' A)) by
          ext x; by_cases hx : x ∈ B <;> simp [hx, mul_assoc],
        show (fun x ↦ A.indicator (fun _ ↦ c') x *
              (c * rt.p0 q (OnePoint.some x) (OnePoint.some '' B))) =
            A.indicator (fun x ↦ (c' * c) * rt.p0 q (OnePoint.some x) (OnePoint.some '' B)) by
          ext x; by_cases hx : x ∈ A <;> simp [hx, mul_assoc],
        lintegral_indicator hBm, lintegral_indicator hAm,
        lintegral_const_mul _ (hkp_m hAm), lintegral_const_mul _ (hkp_m hBm),
        mul_comm c' c, hset_symm B A hBm hAm]) hf).symm) hg

omit [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] in
private lemma p0_integral_cc_eq_sgMod_qe {ℰ : SymmetricDirichletForm m}
    {cp : CoreProps ℰ} (rt : RawRationalKernel cp) (q : {q : ℚ // 0 < q})
    (g : C_c(E, ℝ)) {tg : E → ℝ} (htg_qc : ℰ.IsQuasiContinuous tg)
    (htg_ae : tg =ᵐ[m] ((semigroup ℰ) (qToNN q) (toLpCc g) : E → ℝ)) :
    ℰ.IsPolarZero {x : E |
      ∫ y, Option.elim y 0 (g : E → ℝ) ∂(rt.p0 q (OnePoint.some x)) ≠ tg x} := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have _ : ∀ q', IsMarkovKernel (rt.p0 q') := rt.isMarkov
  choose f hfB₀ hf_lt using fun j : ℕ ↦ cp.dense g (1 / ((j : ℝ) + 1)) (by positivity)
  have hpol_j : ∀ j : ℕ, ℰ.IsPolarZero {x : E |
      1 / ((j : ℝ) + 1) < |cp.rcn.sgMod q ⟨f j, hfB₀ j⟩ x - tg x|} := fun j ↦ by
    let δ : ℝ := 1 / ((j : ℝ) + 1); have hδ0 : 0 ≤ δ := by positivity
    let d : C_c(E, ℝ) := f j - g; let dp := d ⊔ 0; let dn := (0 - d) ⊔ 0
    have hdiff_lp : toLpCc (m := m) (f j) - toLpCc g = toLpCc dp - toLpCc dn := by
      rw [← lp_pos_sub_neg_cc d]; exact Lp.ext (by
        filter_upwards [Lp.coeFn_sub (toLpCc (m := m) (f j)) (toLpCc g),
          (memLp_two_of_cc (m := m) _).coeFn_toLp, (memLp_two_of_cc (m := m) _).coeFn_toLp,
          (memLp_two_of_cc (m := m) _).coeFn_toLp] with x a b c d'
        rw [a, Pi.sub_apply, b, c, d']; rfl)
    have hsub_p := (semigroup_subMarkov ℰ) (qToNN q) hδ0 (f := toLpCc dp)
      (by filter_upwards [(memLp_two_of_cc (m := m) dp).coeFn_toLp] with x hx
          rw [hx]; exact le_sup_right)
      (by filter_upwards [(memLp_two_of_cc (m := m) dp).coeFn_toLp] with x hx
          rw [hx]; exact max_le ((le_abs_self _).trans (hf_lt j x).le) hδ0)
    have hsub_n := (semigroup_subMarkov ℰ) (qToNN q) hδ0 (f := toLpCc dn)
      (by filter_upwards [(memLp_two_of_cc (m := m) dn).coeFn_toLp] with x hx
          rw [hx]; exact le_sup_right)
      (by filter_upwards [(memLp_two_of_cc (m := m) dn).coeFn_toLp] with x hx
          rw [hx]; change max (0 - (f j x - g x)) 0 ≤ δ
          exact max_le (by have := (abs_lt.mp (hf_lt j x)).1; linarith) hδ0)
    refine IsQuasiContinuous.isPolarZero_lt_of_ae_le
      (IsQuasiContinuous.abs (IsQuasiContinuous.sub (cp.rcn.sgMod_qc q ⟨f j, hfB₀ j⟩) htg_qc))
      (IsQuasiContinuous.const ℰ δ) ?_
    filter_upwards [cp.rcn.sgMod_ae q ⟨f j, hfB₀ j⟩, htg_ae,
      Lp.coeFn_sub ((semigroup ℰ) (qToNN q) (toLpCc (f j)))
        ((semigroup ℰ) (qToNN q) (toLpCc g)),
      Lp.coeFn_sub ((semigroup ℰ) (qToNN q) (toLpCc dp))
        ((semigroup ℰ) (qToNN q) (toLpCc dn)),
      hsub_p.1, hsub_p.2, hsub_n.1, hsub_n.2] with x h1 h2 h3 h4 hp0 hpδ hn0 hnδ
    rw [h1, h2]
    have hpt := congrArg (fun z : Lp ℝ 2 m ↦ (z : E → ℝ) x)
      (show (semigroup ℰ) (qToNN q) (toLpCc (f j)) - (semigroup ℰ) (qToNN q) (toLpCc g) =
          (semigroup ℰ) (qToNN q) (toLpCc dp) - (semigroup ℰ) (qToNN q) (toLpCc dn) by
        rw [← map_sub, ← map_sub, hdiff_lp])
    simp only [h3, h4, Pi.sub_apply] at hpt; dsimp only [Pi.zero_apply, δ] at hp0 hpδ hn0 hnδ
    change |(((semigroup ℰ) (qToNN q) (toLpCc (f j)) : E → ℝ) x -
      ((semigroup ℰ) (qToNN q) (toLpCc g) : E → ℝ) x)| ≤ δ
    rw [hpt, abs_le]; exact ⟨by linarith, by linarith⟩
  refine (isPolarZero_union ℰ rt.N₁_polar
    (isPolarZero_iUnion_countable ℰ hpol_j)).mono fun x hx ↦ ?_
  by_contra hnot
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt] at hnot
  apply hx; refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  have hint_diff : |cp.rcn.sgMod q ⟨f j, hfB₀ j⟩ x -
      ∫ y, Option.elim y 0 (g : E → ℝ) ∂(rt.p0 q (OnePoint.some x))| ≤ 1 / ((j : ℝ) + 1) := by
    rw [← rt.integral_core q ⟨f j, hfB₀ j⟩ x hnot.1,
      ← integral_sub (integrable_option_elim_cc _ (f j)) (integrable_option_elim_cc _ g)]
    refine abs_integral_le_integral_abs.trans <|
      (integral_mono ((integrable_option_elim_cc _ _).sub (integrable_option_elim_cc _ _)).abs
        (integrable_const (1 / ((j : ℝ) + 1))) fun y ↦ by cases y with
          | infty => simp only [Pi.sub_apply, option_elim_infty, sub_self, abs_zero]; positivity
          | coe z => exact (hf_lt j z).le).trans_eq (by simp)
  rw [Real.dist_eq, abs_sub_comm]
  linarith [abs_sub_le (tg x) (cp.rcn.sgMod q ⟨f j, hfB₀ j⟩ x)
    (∫ y, Option.elim y 0 (g : E → ℝ) ∂(rt.p0 q (OnePoint.some x))),
    abs_sub_comm (tg x) (cp.rcn.sgMod q ⟨f j, hfB₀ j⟩ x), hnot.2 j, hint_diff]

/-- For every bounded Borel-measurable quasi-continuous modification `u_tilde` of a domain element
`u ∈ ℰ.domain`, integrating `u_tilde` against `p0 q (OnePoint.some x)` agrees quasi-everywhere
with any quasi-continuous modification `tu_tilde` of `T_q u`. -/
theorem p0_integral_bdd_qc_qe {ℰ : SymmetricDirichletForm m} (hReg : ℰ.IsRegular)
    {cp : CoreProps ℰ} (rt : RawRationalKernel cp) (q : {q : ℚ // 0 < q})
    (u : ℰ.domain) {u_tilde tu_tilde : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_qc : ℰ.IsQuasiContinuous u_tilde) (hu_ae : u_tilde =ᵐ[m] (u : E → ℝ))
    (hu_meas : Measurable u_tilde) (hu_bdd : ∀ x, |u_tilde x| ≤ M)
    (htu_qc : ℰ.IsQuasiContinuous tu_tilde)
    (htu_ae : tu_tilde =ᵐ[m] ((semigroup ℰ) (qToNN q) (u : Lp ℝ 2 m) : E → ℝ)) :
    ℰ.IsPolarZero {x : E |
      ∫ y, Option.elim y 0 u_tilde ∂(rt.p0 q (OnePoint.some x)) ≠ tu_tilde x} := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have _ : ∀ q', IsMarkovKernel (rt.p0 q') := rt.isMarkov
  have hqPos : (0 : ℝ≥0) < qToNN q := by exact_mod_cast Rat.cast_pos.mpr q.2
  let clamp : ℝ → ℝ := fun t ↦ max (-M) (min M t)
  have hcl_lip : ∀ a b : ℝ, |clamp a - clamp b| ≤ |a - b| := fun a b ↦ by
    have haux : ∀ x y : ℝ, clamp x ≤ clamp y + |x - y| := fun x y ↦
      max_le (by linarith [le_max_left (-M) (min M y), abs_nonneg (x - y)]) <| by
        have : min M x ≤ min M y + |x - y| := by
          rw [min_add]; exact le_min (by linarith [min_le_left M x, abs_nonneg (x - y)])
            (by linarith [min_le_right M x, le_abs_self (x - y)])
        linarith [le_max_right (-M) (min M y)]
    rw [abs_le]; exact ⟨by linarith [haux b a, abs_sub_comm a b], by linarith [haux a b]⟩
  have hcl_id : ∀ t : ℝ, |t| ≤ M → clamp t = t := fun t ht ↦ by
    rw [abs_le] at ht; simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  choose v g hvg_ae hvu_en using fun n : ℕ ↦
    ((ℰ.isRegular_iff).mp hReg).1 u (1 / ((n : ℝ) + 1)) (by positivity)
  have hvn_tend : Tendsto (fun n ↦ ℰ.innerOne (v n - u) (v n - u)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ ℰ.innerOne_nonneg _) (fun n ↦ (hvu_en n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, W, hφ_mono, hWo, _, hWcap, hunif_g⟩ :=
    (exists_subseq_tendstoUniformlyOn_onePoint_of_tendsto_innerOne ℰ) v u
      (fun n ↦ (g n : E → ℝ)) u_tilde
      (fun n ↦ ⟨IsQuasiContinuous.of_continuous (g n).continuous, (hvg_ae n).symm⟩)
      ⟨hu_qc, hu_ae⟩ hvn_tend
  let h : ℕ → C_c(E, ℝ) := fun n ↦
    ⟨⟨clamp ∘ (g (φ n) : E → ℝ),
      (continuous_const.max (continuous_const.min continuous_id)).comp (g (φ n)).continuous⟩,
      (g (φ n)).hasCompactSupport.comp_left (hcl_id 0 (by simpa using hM))⟩
  have hh_abs : ∀ n x, |h n x| ≤ M := fun n x ↦
    abs_le.mpr ⟨le_max_left (-M) _, max_le (by linarith) (min_le_left M _)⟩
  let thDom : ℕ → ℰ.domain := fun n ↦
    ⟨(semigroup ℰ) (qToNN q) (toLpCc (h n)), (semigroup_mem_domain_of_pos ℰ) hqPos _⟩
  let tuDom : ℰ.domain :=
    ⟨(semigroup ℰ) (qToNN q) (u : Lp ℝ 2 m), (semigroup_mem_domain ℰ) _ u⟩
  choose th_tilde hth_qc hth_ae using
    fun n ↦ ℰ.exists_quasiContinuous_modification hReg (thDom n)
  have hth_tend :
      Tendsto (fun n ↦ ℰ.innerOne (thDom n - tuDom) (thDom n - tuDom)) atTop (𝓝 0) := by
    have hL2_le : ∀ n, ‖toLpCc (m := m) (h n) - (u : Lp ℝ 2 m)‖ ≤
        ‖(v (φ n) : Lp ℝ 2 m) - (u : Lp ℝ 2 m)‖ := fun n ↦ by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [Lp.coeFn_sub (toLpCc (m := m) (h n)) (u : Lp ℝ 2 m),
        Lp.coeFn_sub (v (φ n) : Lp ℝ 2 m) (u : Lp ℝ 2 m), hvg_ae (φ n),
        (memLp_two_of_cc (m := m) (h n)).coeFn_toLp, hu_ae] with x h1 h2 h3 h4 h5
      rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h4, Real.norm_eq_abs, Real.norm_eq_abs, h3]
      calc |(h n) x - (u : E → ℝ) x|
          = |clamp (g (φ n) x) - clamp ((u : E → ℝ) x)| := by
              rw [hcl_id ((u : E → ℝ) x) (by rw [← h5]; exact hu_bdd x)]; rfl
        _ ≤ |g (φ n) x - (u : E → ℝ) x| := hcl_lip _ _
    have ht_rhs : Tendsto (fun n ↦ (1 / (2 * (qToNN q : ℝ)) + 1) *
        ℰ.innerOne (v (φ n) - u) (v (φ n) - u)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        Tendsto.const_mul (1 / (2 * (qToNN q : ℝ)) + 1) (hvn_tend.comp hφ_mono.tendsto_atTop)
    refine squeeze_zero (fun _ ↦ ℰ.innerOne_nonneg _) (fun n ↦ ?_) ht_rhs
    let d : Lp ℝ 2 m := toLpCc (m := m) (h n) - (u : Lp ℝ 2 m)
    have heq : thDom n - tuDom =
        ⟨(semigroup ℰ) (qToNN q) d, (semigroup_mem_domain_of_pos ℰ) hqPos d⟩ :=
      Subtype.ext (map_sub _ _ _).symm
    rw [heq, ℰ.innerOne_apply, real_inner_self_eq_norm_sq]
    have hform := (form_semigroup_le_div ℰ) hqPos d
    have hcontr : ‖(semigroup ℰ) (qToNN q) d‖ ≤ ‖d‖ := by
      have h1 := ((semigroup ℰ) (qToNN q)).le_opNorm d
      have h2 : ‖(semigroup ℰ) (qToNN q)‖ ≤ 1 := (semigroup ℰ).contracting (qToNN q)
      nlinarith [norm_nonneg d]
    have hsq2 : ‖d‖ ^ 2 ≤ ℰ.innerOne (v (φ n) - u) (v (φ n) - u) := by
      have hsub_coe : ((v (φ n) - u : ℰ.domain) : Lp ℝ 2 m) =
          (v (φ n) : Lp ℝ 2 m) - (u : Lp ℝ 2 m) := Submodule.coe_sub ℰ.domain (v (φ n)) u
      have h1 : ‖d‖ ^ 2 ≤ ‖((v (φ n) - u : ℰ.domain) : Lp ℝ 2 m)‖ ^ 2 := by
        rw [hsub_coe]; exact pow_le_pow_left₀ (norm_nonneg _) (hL2_le n) 2
      exact h1.trans (ℰ.lp_norm_sq_le_innerOne (v (φ n) - u))
    have hstep1 :
        ℰ.form ⟨(semigroup ℰ) (qToNN q) d, (semigroup_mem_domain_of_pos ℰ) hqPos d⟩
            ⟨(semigroup ℰ) (qToNN q) d, (semigroup_mem_domain_of_pos ℰ) hqPos d⟩ +
          ‖(semigroup ℰ) (qToNN q) d‖ ^ 2 ≤
        ‖d‖ ^ 2 / (2 * (qToNN q : ℝ)) + ‖d‖ ^ 2 :=
      add_le_add hform (pow_le_pow_left₀ (norm_nonneg _) hcontr 2)
    have hstep2 : ‖d‖ ^ 2 / (2 * (qToNN q : ℝ)) + ‖d‖ ^ 2 =
        (1 / (2 * (qToNN q : ℝ)) + 1) * ‖d‖ ^ 2 := by ring
    exact (hstep1.trans_eq hstep2).trans (mul_le_mul_of_nonneg_left hsq2 (by positivity))
  obtain ⟨ψ, W', hψ_mono, _, _, hW'cap, hunif_th⟩ :=
    (exists_subseq_tendstoUniformlyOn_onePoint_of_tendsto_innerOne ℰ) thDom tuDom
      th_tilde tu_tilde (fun n ↦ ⟨hth_qc n, hth_ae n⟩) ⟨htu_qc, htu_ae⟩ hth_tend
  have hW_oc : ∀ k, ℰ.openCap (W k) < ⊤ := fun k ↦ by
    rw [← ℰ.cap_eq_openCap (hWo k)]
    exact (hWcap k).trans_le (le_of_lt (ENNReal.pow_lt_top (by norm_num)))
  let eW : ℕ → ℰ.domain := fun k ↦
    ⟨(semigroup ℰ) (qToNN q) (ℰ.equilibriumPotential (hW_oc k) : Lp ℝ 2 m),
      (semigroup_mem_domain ℰ) _ _⟩
  choose eW_tilde heW_qc heW_ae using
    fun k ↦ ℰ.exists_quasiContinuous_modification hReg (eW k)
  have heW_tend_pol := isPolarZero_not_tendsto_zero_of_innerOne_le ℰ heW_qc heW_ae fun k ↦
    ((innerOne_semigroup_le ℰ) _ _).trans <| by
      rw [ℰ.equilibriumPotential_innerOne, ← ℰ.cap_eq_openCap (hWo k)]
      simpa only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div] using
        ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num)) (hWcap k).le
  refine (isPolarZero_union ℰ (isPolarZero_union ℰ (isPolarZero_union ℰ
      (isPolarZero_iInter_of_cap_lt ℰ hW'cap) heW_tend_pol)
      (isPolarZero_iUnion_countable ℰ fun k ↦
        p0_open_le_equilibriumPotential_qe rt q (hWo k) (hW_oc k) (heW_qc k) (heW_ae k)))
      (isPolarZero_iUnion_countable ℰ fun n ↦
        p0_integral_cc_eq_sgMod_qe rt q (h (ψ n)) (hth_qc (ψ n)) (hth_ae (ψ n)))).mono
      fun x hx ↦ ?_
  by_contra hxZ
  simp only [mem_union, mem_iInter, mem_iUnion, mem_ofPred_eq, not_or, not_forall, not_exists,
    not_lt, not_not] at hxZ
  obtain ⟨⟨⟨⟨k', hk'⟩, hx_eW⟩, hx_W_le⟩, hx_cc⟩ := hxZ
  have hth_pt : Tendsto (fun n ↦ th_tilde (ψ n) x) atTop (𝓝 (tu_tilde x)) :=
    (hunif_th k').tendsto_at (x := OnePoint.some x) (by
      simp only [mem_compl_iff, mem_image, not_exists, not_and]
      exact fun _ hz hzx ↦ hk' (Option.some_injective E hzx ▸ hz))
  have hint_tend : Tendsto (fun n ↦
      ∫ y, Option.elim y 0 (h (ψ n) : E → ℝ) ∂(rt.p0 q (OnePoint.some x)))
      atTop (𝓝 (∫ y, Option.elim y 0 u_tilde ∂(rt.p0 q (OnePoint.some x)))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hpW_tend : Tendsto (fun k ↦ (rt.p0 q (OnePoint.some x) (OnePoint.some '' W k)).toReal)
        atTop (𝓝 0) := by
      have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx_eW)
      simp only [Function.comp_def, ENNReal.toReal_zero] at ht
      exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
        (fun k ↦ ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx_W_le k)) ht
    obtain ⟨k, hk⟩ := (hpW_tend.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (2 * (2 * M + 1))))).exists
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp (hunif_g k) (ε / 2)
      (half_pos hε)).exists_forall_of_atTop
    obtain ⟨N₀, hN₀⟩ :=
      eventually_atTop.mp (hψ_mono.tendsto_atTop.eventually (eventually_ge_atTop N))
    refine ⟨N₀, fun n hn ↦ ?_⟩
    let μx := rt.p0 q (OnePoint.some x); let sW : Set (OnePoint E) := OnePoint.some '' W k
    have hsW_m : MeasurableSet sW :=
      (measurableSet_onePoint_some_image_iff (E := E)).mpr (hWo k).measurableSet
    have hint_u : Integrable (fun y : OnePoint E ↦ Option.elim y 0 u_tilde) μx :=
      Integrable.of_bound (measurable_option_elim 0 hu_meas).aestronglyMeasurable M
        (Eventually.of_forall fun y ↦ by cases y with
          | infty => simpa [option_elim_infty] using hM
          | coe z => simpa [option_elim_some] using hu_bdd z)
    have hint_h := integrable_option_elim_cc μx (h (ψ n))
    rw [Real.dist_eq, ← integral_sub hint_h hint_u]
    have hle_abs := abs_integral_le_integral_abs (f := fun y ↦
      Option.elim y 0 (h (ψ n) : E → ℝ) - Option.elim y 0 u_tilde) (μ := μx)
    have hsplit := (integral_add_compl hsW_m (hint_h.sub hint_u).abs).symm
    simp only [Pi.sub_apply] at hsplit
    have hpart1 :
        ∫ y in sW, |Option.elim y 0 (h (ψ n) : E → ℝ) - Option.elim y 0 u_tilde| ∂μx ≤
        (2 * M + 1) * (μx sW).toReal :=
      (setIntegral_mono_on (hint_h.sub hint_u).abs.integrableOn
        (integrableOn_const (C := 2 * M + 1) (by simp))
        hsW_m fun y _ ↦ by
          cases y with
          | infty => simp only [Pi.sub_apply, option_elim_infty, sub_self, abs_zero]; linarith
          | coe z =>
            change |h (ψ n) z - u_tilde z| ≤ 2 * M + 1
            linarith [abs_sub (h (ψ n) z) (u_tilde z), hh_abs (ψ n) z, hu_bdd z]).trans_eq
        (by simp [Measure.real, mul_comm])
    have hpart2 :
        ∫ y in sWᶜ, |Option.elim y 0 (h (ψ n) : E → ℝ) - Option.elim y 0 u_tilde| ∂μx ≤
        ε / 2 := by
      have h1 : ∫ y in sWᶜ, |Option.elim y 0 (h (ψ n) : E → ℝ) - Option.elim y 0 u_tilde| ∂μx ≤
          ∫ _ in sWᶜ, (ε / 2 : ℝ) ∂μx :=
        setIntegral_mono_on (hint_h.sub hint_u).abs.integrableOn
          (integrableOn_const (C := ε / 2) (by simp)) hsW_m.compl fun y hy ↦ by
            have hdist := hN (ψ n) (hN₀ n hn) y hy; rw [Real.dist_eq, abs_sub_comm] at hdist
            cases y with
            | infty => simp only [option_elim_infty, sub_self, abs_zero]; positivity
            | coe z =>
              change |clamp (g (φ (ψ n)) z) - u_tilde z| ≤ ε / 2
              rw [← hcl_id (u_tilde z) (hu_bdd z)]; exact (hcl_lip _ _).trans hdist.le
      rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
      have hprob : (μx sWᶜ).toReal ≤ 1 := by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μx) (s := sWᶜ))
      nlinarith
    have hlt1 : (2 * M + 1) * (μx sW).toReal < ε / 2 :=
      (mul_lt_mul_of_pos_left hk (by positivity)).trans_eq (by field_simp)
    linarith
  apply hx; simp_rw [hx_cc] at hint_tend; exact tendsto_nhds_unique hint_tend hth_pt

end RawKernels

end PaperLib.ProbabilityTheory.SymmetricDirichletForm
