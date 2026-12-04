/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletHunt.OnePointTopology
public import PaperLib.Probability.MarkovProcess.DirichletHunt.RegularCoreNest
public import PaperLib.Probability.MarkovProcess.FukushimaDirichlet
public import Mathlib.Probability.Kernel.Composition.Comp

import PaperLib.Probability.MarkovProcess.DirichletHunt.ExcessiveDomination
import PaperLib.Probability.MarkovProcess.DirichletHunt.RationalKernel
import PaperLib.Probability.MarkovProcess.DirichletHunt.SemigroupRegularity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Rational-Time Markov Transition Systems and Properly Exceptional Sets

Constructs the rational-time Markov transition semigroup on `(OnePoint E, borel (OnePoint E))`
associated with a regular symmetric Dirichlet form `ℰ` on a locally compact, Hausdorff,
second-countable space `E` with a Radon-finite positive open-measure `m`:

1. `ω`-stage construction of a properly exceptional Borel polar set `exc = ⋃ n, excSeq n`, open
   exhaustions `excOpen`, bounded Borel equilibrium potentials `nestPot` and `excPot`, and bounded
   Borel resolvent versions `resBorel` built over the raw Riesz–Markov–Kakutani kernels of
   `RationalKernel`.
2. Packaging into `RationalTransitionSemigroup ℰ` with trapped Markov kernels `kernel q` satisfying
   Chapman–Kolmogorov, `m`-symmetry, proper exceptionality of `exc`, and the supermedian
   inequalities.

All results are proved under standard Lean axioms with zero external axioms.
-/

public section

universe u

open CompactlySupportedContinuousMap Filter MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory
  Topology

open ProbabilityTheory ProbabilityTheory.SymmetricDirichletForm

namespace PaperLib.ProbabilityTheory.SymmetricDirichletForm

/-! ### Section 1: `ω`-Stage Properly Exceptional Set and Resolvent Helpers -/

section OmegaStage

variable {E : Type u} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsFiniteMeasureOnCompacts m]

omit [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts m] in
private lemma option_elim_infty {α : Type*} (a : α) (f : E → α) :
    Option.elim (OnePoint.infty : OnePoint E) a f = a := rfl

omit [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts m] in
private lemma option_elim_some {α : Type*} (a : α) (f : E → α) (x : E) :
    Option.elim (OnePoint.some x : OnePoint E) a f = f x := rfl

omit [BorelSpace E] [IsFiniteMeasureOnCompacts m] in
private lemma isPolarZero_eq_one_on_open_of_equilibriumPotential (ℰ : SymmetricDirichletForm m)
    {W : Set E} (hWo : IsOpen W) (hW : ℰ.openCap W < ⊤) {e_tilde : E → ℝ}
    (he_qc : ℰ.IsQuasiContinuous e_tilde)
    (he_ae : e_tilde =ᵐ[m] (ℰ.equilibriumPotential hW : E → ℝ)) :
    ℰ.IsPolarZero {x ∈ W | e_tilde x ≠ 1} := by
  obtain ⟨h0, h1, hW1⟩ := ℰ.equilibriumPotential_ae_properties hW
  obtain ⟨φ, _, _, hφ_bnd, hφ_tend⟩ := exists_monotone_tendsto_indicator_open
    (S := (Set.univ : Set C_c(E, ℝ))) (fun f _ hε ↦ ⟨f, trivial, fun x ↦ by simpa using hε⟩)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial) trivial hWo
  have hlt_n : ∀ n, ℰ.IsPolarZero {x | e_tilde x < φ n x} := fun n ↦
    IsQuasiContinuous.isPolarZero_lt_of_ae_le
      (IsQuasiContinuous.of_continuous (φ n).continuous) he_qc (by
      filter_upwards [he_ae, h0, hW1] with x hxe hx0 hxW
      rw [hxe]; have hle := (hφ_bnd n x).2
      by_cases hmem : x ∈ W
      · simp only [indicator_of_mem hmem] at hle; rwa [hxW hmem]
      · simp only [indicator_of_notMem hmem] at hle; exact hle.trans hx0)
  refine (isPolarZero_union ℰ
    (IsQuasiContinuous.isPolarZero_lt_of_ae_le he_qc (IsQuasiContinuous.const ℰ 1)
      (he_ae.trans_le h1))
    (isPolarZero_iUnion_countable ℰ hlt_n)).mono fun x ⟨hxW, hne⟩ ↦ ?_
  by_cases hgt1 : 1 < e_tilde x
  · exact Or.inl hgt1
  · have htend := hφ_tend x; simp only [indicator_of_mem hxW] at htend
    obtain ⟨n, hn⟩ :=
      (htend.eventually (lt_mem_nhds (lt_of_le_of_ne (not_lt.mp hgt1) hne))).exists
    exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)

omit [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [BorelSpace E] [IsFiniteMeasureOnCompacts m] in
private lemma resolvent_ae_nonneg_and_le (ℰ : SymmetricDirichletForm m)
    {α : ℝ} (hα : 0 < α) {C : ℝ} (hC : 0 < C) {f : Lp ℝ 2 m}
    (hf0 : (0 : E → ℝ) ≤ᵐ[m] (f : E → ℝ)) (hfC : (f : E → ℝ) ≤ᵐ[m] fun _ ↦ C) :
    ((0 : E → ℝ) ≤ᵐ[m] ((ℰ.resolvent hα f : ℰ.domain) : E → ℝ)) ∧
    (((ℰ.resolvent hα f : ℰ.domain) : E → ℝ) ≤ᵐ[m] fun _ ↦ C / α) := by
  have hrm := ℰ.resolvent_isMarkovian hα (f := C⁻¹ • f)
    (by filter_upwards [Lp.coeFn_smul C⁻¹ f, hf0] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (by positivity) h2)
    (by filter_upwards [Lp.coeFn_smul C⁻¹ f, hfC] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, Pi.one_apply, inv_mul_le_iff₀ hC, mul_one]; exact h2)
  rw [show α • ((ℰ.resolvent hα (C⁻¹ • f) : ℰ.domain) : Lp ℝ 2 m) =
      (α * C⁻¹) • ((ℰ.resolvent hα f : ℰ.domain) : Lp ℝ 2 m) by
    rw [map_smul, Submodule.coe_smul_of_tower, smul_smul]] at hrm
  refine ⟨?_, ?_⟩
  · filter_upwards [hrm.1, Lp.coeFn_smul (α * C⁻¹)
      ((ℰ.resolvent hα f : ℰ.domain) : Lp ℝ 2 m)] with x h1 h2
    rw [h2, Pi.smul_apply, smul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  · filter_upwards [hrm.2, Lp.coeFn_smul (α * C⁻¹)
      ((ℰ.resolvent hα f : ℰ.domain) : Lp ℝ 2 m)] with x h1 h2
    rw [h2, Pi.smul_apply, smul_eq_mul] at h1; dsimp only [Pi.one_apply] at h1; rw [le_div_iff₀ hα]
    have hmul := mul_le_mul_of_nonneg_left h1 hC.le
    have : C * (α * C⁻¹ * ((ℰ.resolvent hα f : ℰ.domain) : E → ℝ) x) =
        ((ℰ.resolvent hα f : ℰ.domain) : E → ℝ) x * α := by field_simp
    linarith

private structure OpenPotBundle {ℰ : SymmetricDirichletForm m} {cp : CoreProps ℰ}
    (rt : RawRationalKernel cp) (W : ℕ → Set E) where
  pot : ℕ → E → ℝ
  bad : Set E
  bad_meas : MeasurableSet bad
  bad_polar : ℰ.IsPolarZero bad
  pot_meas : ∀ k, Measurable (pot k)
  pot_bounds : ∀ k x, 0 ≤ pot k x ∧ pot k x ≤ 1
  pot_eq_one : ∀ k x, x ∈ W k → x ∉ bad → pot k x = 1
  pot_tendsto_zero : ∀ x, x ∉ bad → Tendsto (fun k ↦ pot k x) atTop (𝓝 0)
  pot_supermedian : ∀ (k : ℕ) (q : {q : ℚ // 0 < q}) x, x ∉ bad →
    ∫ z, Option.elim z 0 (pot k) ∂(rt.p0 q (OnePoint.some x)) ≤ Real.exp (q.1 : ℝ) * pot k x

private lemma exists_openPotBundle {ℰ : SymmetricDirichletForm m} (hReg : ℰ.IsRegular)
    {cp : CoreProps ℰ} (rt : RawRationalKernel cp) {W : ℕ → Set E}
    (hWo : ∀ k, IsOpen (W k)) (hWcap : ∀ k, ℰ.cap (W k) < (8 : ℝ≥0∞)⁻¹ ^ k) :
    Nonempty (OpenPotBundle rt W) := by
  classical
  have hWoc : ∀ k, ℰ.openCap (W k) < ⊤ := fun k ↦ by
    rw [← ℰ.cap_eq_openCap (hWo k)]
    exact (hWcap k).trans_le (le_of_lt (ENNReal.pow_lt_top (by norm_num)))
  let e : ℕ → ℰ.domain := fun k ↦ ℰ.equilibriumPotential (hWoc k)
  choose eQC heQC_qc heQC_ae using fun k ↦ ℰ.exists_quasiContinuous_modification hReg (e k)
  obtain ⟨U, hUo, _, hUcap, hUcont⟩ :=
    (exists_open_nest_of_countable_isQuasiContinuous ℰ) eQC heQC_qc
  let pot : ℕ → E → ℝ := fun k x ↦ if x ∈ ⋂ j, U j then 0 else max 0 (min 1 (eQC k x))
  have hpot_mq : ∀ k, Measurable (pot k) ∧ ℰ.IsQuasiContinuous (pot k) := fun k ↦
    clamped_nest_meas_qc ℰ hUo hUcap (hUcont k) 0 1
      (fun _ hx ↦ by simp only [pot, hx, ↓reduceIte])
      (fun _ hx ↦ by simp only [pot, hx, ↓reduceIte])
  have hpot_b : ∀ k x, 0 ≤ pot k x ∧ pot k x ≤ 1 := fun k x ↦ by
    dsimp [pot]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hpot_ae : ∀ k, pot k =ᵐ[m] (e k : E → ℝ) := fun k ↦ by
    obtain ⟨h0, h1, _⟩ := ℰ.equilibriumPotential_ae_properties (hWoc k)
    filter_upwards [ae_notMem_of_isPolarZero ℰ (isPolarZero_iInter_of_cap_lt ℰ hUcap),
      heQC_ae k, h0, h1] with x hxUI hxe hx0 hx1
    have h0' : 0 ≤ (e k : E → ℝ) x := hx0; have h1' : (e k : E → ℝ) x ≤ 1 := hx1
    simp only [pot, hxUI, ↓reduceIte, hxe, min_eq_right h1', max_eq_right h0']
  have h_sup_pol : ∀ p : ℕ × {q : ℚ // 0 < q}, ℰ.IsPolarZero {x : E |
      Real.exp (p.2.1 : ℝ) * pot p.1 x <
        ∫ z, Option.elim z 0 (pot p.1) ∂(rt.p0 p.2 (OnePoint.some x))} := fun ⟨k, q⟩ ↦ by
    obtain ⟨te, hte_qc, hte_ae⟩ := ℰ.exists_quasiContinuous_modification hReg
      ⟨(semigroup ℰ) (qToNN q) (e k : Lp ℝ 2 m), (semigroup_mem_domain ℰ) _ (e k)⟩
    have hint_pol := p0_integral_bdd_qc_qe hReg rt q (e k) zero_le_one (hpot_mq k).2 (hpot_ae k)
      (hpot_mq k).1 (fun x ↦ abs_le.mpr ⟨by linarith [(hpot_b k x).1], (hpot_b k x).2⟩)
      hte_qc hte_ae
    have hex_pol : ℰ.IsPolarZero {x | Real.exp (q.1 : ℝ) * pot k x < te x} := by
      refine IsQuasiContinuous.isPolarZero_lt_of_ae_le hte_qc
        (IsQuasiContinuous.smul (Real.exp (q.1 : ℝ)) (hpot_mq k).2) ?_
      filter_upwards [hte_ae, hpot_ae k, (equilibriumPotential_excessive ℰ) (hWoc k) (qToNN q),
        Lp.coeFn_smul (Real.exp (-(qToNN q : ℝ)))
          ((semigroup ℰ) (qToNN q) (e k : Lp ℝ 2 m))] with x h1 h2 h3 h4
      rw [h1, h2]
      have h3' : Real.exp (-(qToNN q : ℝ)) *
          ((semigroup ℰ) (qToNN q) (e k : Lp ℝ 2 m) : E → ℝ) x ≤ (e k : E → ℝ) x := by
        simpa only [h4, Pi.smul_apply, smul_eq_mul, e] using h3
      have hq_eq : (qToNN q : ℝ) = (q.1 : ℝ) := rfl; rw [hq_eq] at h3'
      have hmul := mul_le_mul_of_nonneg_left h3' (Real.exp_pos (q.1 : ℝ)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    refine (isPolarZero_union ℰ hint_pol hex_pol).mono fun x hx ↦ ?_
    by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_ne_iff, not_lt] at hnot
    dsimp only [mem_ofPred_eq] at hx; rw [hnot.1] at hx; exact (not_lt_of_ge hnot.2) hx
  obtain ⟨bad, hbad_m, hbad_sub, hbad_p⟩ := (exists_borel_isPolarZero_superset ℰ)
    (isPolarZero_union ℰ (isPolarZero_union ℰ (isPolarZero_union ℰ
      (isPolarZero_iInter_of_cap_lt ℰ hUcap)
      (isPolarZero_iUnion_countable ℰ fun k ↦
        isPolarZero_eq_one_on_open_of_equilibriumPotential ℰ (hWo k) (hWoc k)
          (hpot_mq k).2 (hpot_ae k)))
      (isPolarZero_not_tendsto_zero_of_innerOne_le ℰ (fun k ↦ (hpot_mq k).2) hpot_ae fun k ↦ by
        rw [ℰ.equilibriumPotential_innerOne, ← ℰ.cap_eq_openCap (hWo k)]
        simpa only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div] using
          ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num)) (hWcap k).le))
      (isPolarZero_iUnion_countable ℰ h_sup_pol))
  exact ⟨⟨pot, bad, hbad_m, hbad_p, fun k ↦ (hpot_mq k).1, hpot_b,
    fun k x hxW hxB ↦ by
      by_contra h
      exact hxB (hbad_sub (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hxW, h⟩))))),
    fun x hxB ↦ by by_contra h; exact hxB (hbad_sub (Or.inl (Or.inr h))),
    fun k q x hxB ↦ by
      by_contra h
      exact hxB (hbad_sub (Or.inr (mem_iUnion.mpr ⟨(k, q), not_le.mp h⟩)))⟩⟩

private structure ExcStage {ℰ : SymmetricDirichletForm m} {cp : CoreProps ℰ}
    (rt : RawRationalKernel cp) where
  B : Set E
  B_meas : MeasurableSet B
  B_polar : ℰ.IsPolarZero B
  W : ℕ → Set E
  W_open : ∀ k, IsOpen (W k)
  W_anti : Antitone W
  B_sub_W : ∀ k, B ⊆ W k
  W_cap : ∀ k, ℰ.cap (W k) < (8 : ℝ≥0∞)⁻¹ ^ k
  bundle : OpenPotBundle rt W

private lemma mkExcStage {ℰ : SymmetricDirichletForm m} (hReg : ℰ.IsRegular)
    {cp : CoreProps ℰ} (rt : RawRationalKernel cp)
    (B : Set E) (hBm : MeasurableSet B) (hBp : ℰ.IsPolarZero B) :
    Nonempty {s : ExcStage rt // s.B = B} := by
  choose G hGo hBG hGcap using fun k : ℕ ↦ (exists_open_superset_cap_lt_of_isPolarZero ℰ) hBp
    (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < (8 : ℝ≥0∞)⁻¹) k)
  let W : ℕ → Set E := fun k ↦ ⋂ j ∈ Finset.range (k + 1), G j
  have hWo : ∀ k, IsOpen (W k) := fun k ↦ isOpen_biInter_finset fun j _ ↦ hGo j
  have hWcap : ∀ k, ℰ.cap (W k) < (8 : ℝ≥0∞)⁻¹ ^ k := fun k ↦
    (ℰ.cap_mono (biInter_subset_of_mem (Finset.self_mem_range_succ k))).trans_lt (hGcap k)
  obtain ⟨bun⟩ := exists_openPotBundle hReg rt hWo hWcap
  exact ⟨⟨⟨B, hBm, hBp, W, hWo, fun _ _ hab _ hx ↦ mem_iInter₂.mpr fun j hj ↦
    mem_iInter₂.mp hx j (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.add_le_add_right hab 1))),
    fun _ _ hx ↦ mem_iInter₂.mpr fun j _ ↦ hBG j hx, hWcap, bun⟩, rfl⟩⟩

private structure StageZero {ℰ : SymmetricDirichletForm m} {cp : CoreProps ℰ}
    (rt : RawRationalKernel cp) where
  exc0 : Set E
  exc0_meas : MeasurableSet exc0
  exc0_polar : ℰ.IsPolarZero exc0
  N₁_sub : rt.N₁ ⊆ exc0
  nestBun : OpenPotBundle rt cp.rcn.nest
  nestBad_sub : nestBun.bad ⊆ exc0
  resC : {q : ℚ // 0 < q} → cp.B₀ → E → ℝ
  resC_meas : ∀ α f, Measurable (resC α f)
  resC_bdd : ∀ α f, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |resC α f x| ≤ M
  resC_eq : ∀ α f x, x ∉ exc0 → resC α f x = cp.rcn.resMod α f x
  res_nn : ∀ α (f : cp.B₀) x, (∀ z, 0 ≤ f.1 z) → x ∉ exc0 → 0 ≤ cp.rcn.resMod α f x
  res_le1 : ∀ α (f : cp.B₀) x, (1 : ℚ) ≤ α.1 → (∀ z, 0 ≤ f.1 z) → x ∉ exc0 →
    cp.rcn.resMod α f x ≤ cp.rcn.resMod ⟨1, zero_lt_one⟩ f x
  res_sup : ∀ α q (f : cp.B₀) x, (∀ z, 0 ≤ f.1 z) → x ∉ exc0 →
    ∫ z, Option.elim z 0 (resC α f) ∂(rt.p0 q (OnePoint.some x)) ≤
      Real.exp ((α.1 : ℝ) * (q.1 : ℝ)) * resC α f x
  sgC : {q : ℚ // 0 < q} → cp.B₀ → E → ℝ
  sgC_eq : ∀ q f x, x ∉ exc0 → sgC q f x = cp.rcn.sgMod q f x
  ck_eq : ∀ q₁ q₂ (f : cp.B₀) x, x ∉ exc0 →
    ∫ y, Option.elim y 0 (sgC q₁ f) ∂(rt.p0 q₂ (OnePoint.some x)) =
      cp.rcn.sgMod ⟨q₁.1 + q₂.1, add_pos q₁.2 q₂.2⟩ f x

private lemma exists_stageZero {ℰ : SymmetricDirichletForm m} (hReg : ℰ.IsRegular)
    {cp : CoreProps ℰ} (rt : RawRationalKernel cp) : Nonempty (StageZero rt) := by
  classical
  have _ : Countable cp.B₀ := cp.count.to_subtype
  obtain ⟨nestBun⟩ := exists_openPotBundle hReg rt cp.rcn.isOpen_nest cp.rcn.cap_nest_lt
  have haeI := ae_notMem_of_isPolarZero ℰ (isPolarZero_iInter_of_cap_lt ℰ cp.rcn.cap_nest_lt)
  choose Mf hMf0 hMf_le using fun f : cp.B₀ ↦ exists_bound_cc f.1
  let B_res : {q : ℚ // 0 < q} → cp.B₀ → ℝ := fun α f ↦ (Mf f + 1) / (α.1 : ℝ)
  have hB_pos : ∀ α f, 0 < B_res α f :=
    fun α f ↦ div_pos (by linarith [hMf0 f]) (Rat.cast_pos.mpr α.2)
  let resC : {q : ℚ // 0 < q} → cp.B₀ → E → ℝ := fun α f x ↦
    if x ∈ ⋂ k, cp.rcn.nest k then 0
    else max (-B_res α f) (min (B_res α f) (cp.rcn.resMod α f x))
  have hresC_mq : ∀ α f, Measurable (resC α f) ∧ ℰ.IsQuasiContinuous (resC α f) := fun α f ↦
    clamped_nest_meas_qc ℰ cp.rcn.isOpen_nest cp.rcn.cap_nest_lt
      (fun k ↦ continuousOn_comp_onePoint_coe (cp.rcn.continuousOn_resMod k α f))
      (-B_res α f) (B_res α f) (fun _ hx ↦ by simp only [resC, hx, ↓reduceIte])
      (fun _ hx ↦ by simp only [resC, hx, ↓reduceIte])
  have hresC_b : ∀ α f x, |resC α f x| ≤ B_res α f := fun α f x ↦ by
    dsimp [resC]; split_ifs
    · rw [abs_zero]; exact (hB_pos α f).le
    · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [hB_pos α f]) (min_le_left _ _)⟩
  have hres_ae_b : ∀ α f, ∀ᵐ x ∂m,
      |((ℰ.resolvent (Rat.cast_pos.mpr α.2) (toLpCc f.1) : ℰ.domain) : E → ℝ) x| ≤
        B_res α f := by
    intro α f; have hα : (0 : ℝ) < (α.1 : ℝ) := Rat.cast_pos.mpr α.2
    have hM1 : (0 : ℝ) < Mf f + 1 := by linarith [hMf0 f]
    let fp : C_c(E, ℝ) := f.1 ⊔ 0; let fn : C_c(E, ℝ) := (0 - f.1) ⊔ 0
    have hfp := resolvent_ae_nonneg_and_le ℰ hα hM1 (f := toLpCc fp)
      (by filter_upwards [(memLp_two_of_cc (m := m) fp).coeFn_toLp] with x h
          rw [h]; exact le_sup_right)
      (by filter_upwards [(memLp_two_of_cc (m := m) fp).coeFn_toLp] with x h
          rw [h]; exact max_le ((le_abs_self _).trans ((hMf_le f x).trans (by linarith))) hM1.le)
    have hfn := resolvent_ae_nonneg_and_le ℰ hα hM1 (f := toLpCc fn)
      (by filter_upwards [(memLp_two_of_cc (m := m) fn).coeFn_toLp] with x h
          rw [h]; exact le_sup_right)
      (by filter_upwards [(memLp_two_of_cc (m := m) fn).coeFn_toLp] with x h
          rw [h]; exact max_le
            (by have := (abs_le.mp (hMf_le f x)).1; change 0 - f.1 x ≤ _; linarith) hM1.le)
    have hsub : (ℰ.resolvent hα (toLpCc f.1) : Lp ℝ 2 m) =
        (ℰ.resolvent hα (toLpCc fp) : Lp ℝ 2 m) - (ℰ.resolvent hα (toLpCc fn) : Lp ℝ 2 m) := by
      dsimp only [fp, fn]; rw [lp_pos_sub_neg_cc f.1, map_sub]; rfl
    filter_upwards [Lp.coeFn_sub (ℰ.resolvent hα (toLpCc fp) : Lp ℝ 2 m)
      (ℰ.resolvent hα (toLpCc fn) : Lp ℝ 2 m), hfp.1, hfp.2, hfn.1, hfn.2] with x hs a b c d
    have hpt := congrArg (fun z : Lp ℝ 2 m ↦ (z : E → ℝ) x) hsub
    rw [hs, Pi.sub_apply] at hpt; dsimp only [Pi.zero_apply, B_res] at a c ⊢
    rw [hpt, abs_le]; exact ⟨by linarith, by linarith⟩
  have hresC_ae : ∀ α f, resC α f =ᵐ[m]
      ((ℰ.resolvent (Rat.cast_pos.mpr α.2) (toLpCc f.1) : ℰ.domain) : E → ℝ) := fun α f ↦ by
    filter_upwards [haeI, cp.rcn.resMod_ae α f, hres_ae_b α f] with x hxI hxr hxb
    rw [abs_le] at hxb; rw [toLpCc_def] at hxb ⊢
    simp only [resC, hxI, ↓reduceIte, hxr, min_eq_right hxb.2, max_eq_right hxb.1]
  let sgC : {q : ℚ // 0 < q} → cp.B₀ → E → ℝ := fun q f x ↦
    if x ∈ ⋂ k, cp.rcn.nest k then 0 else max (-Mf f) (min (Mf f) (cp.rcn.sgMod q f x))
  have hsgC_mq : ∀ q f, Measurable (sgC q f) ∧ ℰ.IsQuasiContinuous (sgC q f) := fun q f ↦
    clamped_nest_meas_qc ℰ cp.rcn.isOpen_nest cp.rcn.cap_nest_lt
      (fun k ↦ continuousOn_comp_onePoint_coe (cp.rcn.continuousOn_sgMod k q f)) (-Mf f) (Mf f)
      (fun _ hx ↦ by simp only [sgC, hx, ↓reduceIte])
      (fun _ hx ↦ by simp only [sgC, hx, ↓reduceIte])
  have hsgC_ae :
      ∀ q f, sgC q f =ᵐ[m] ((semigroup ℰ) (qToNN q) (toLpCc f.1) : E → ℝ) := fun q f ↦ by
    let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
    have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
    have _ : ∀ q', IsMarkovKernel (rt.p0 q') := rt.isMarkov
    filter_upwards [haeI, ae_notMem_of_isPolarZero ℰ rt.N₁_polar, cp.rcn.sgMod_ae q f] with
      x hxI hxN hxs
    have hbd : |cp.rcn.sgMod q f x| ≤ Mf f := by
      rw [← rt.integral_core q f x hxN]
      exact abs_integral_le_integral_abs.trans <|
        (integral_mono (integrable_option_elim_cc _ f.1).abs (integrable_const _) fun y ↦ by
          cases y with
          | infty => simpa [option_elim_infty] using hMf0 f
          | coe z => exact hMf_le f z).trans_eq (by simp)
    rw [abs_le] at hbd; dsimp only [sgC]; rw [qToNN_def, toLpCc_def]
    simp only [hxI, ↓reduceIte]
    rw [min_eq_right hbd.2, max_eq_right hbd.1, hxs]
  have hres_nn_ae : ∀ (α : {q : ℚ // 0 < q}) (f : cp.B₀), (∀ z, 0 ≤ f.1 z) →
      (0 : E → ℝ) ≤ᵐ[m]
        ((ℰ.resolvent (Rat.cast_pos.mpr α.2) (toLpCc f.1) : ℰ.domain) : E → ℝ) :=
    fun α f hf ↦ (resolvent_ae_nonneg_and_le ℰ (Rat.cast_pos.mpr α.2) (C := Mf f + 1)
      (by linarith [hMf0 f]) (f := toLpCc f.1)
      (by filter_upwards [(memLp_two_of_cc (m := m) f.1).coeFn_toLp] with x h
          rw [h]; exact hf x)
      (by filter_upwards [(memLp_two_of_cc (m := m) f.1).coeFn_toLp] with x h
          rw [h]; linarith [le_abs_self (f.1 x), hMf_le f x])).1
  have h1 := isPolarZero_iUnion_countable ℰ fun p : {q : ℚ // 0 < q} × cp.B₀ ↦
    ℰ.isPolarZero_eq_of_ae_eq (hresC_mq p.1 p.2).2 (cp.rcn.resMod_qc p.1 p.2)
      ((hresC_ae p.1 p.2).trans (cp.rcn.resMod_ae p.1 p.2).symm)
  have h2 : ℰ.IsPolarZero (⋃ p : {q : ℚ // 0 < q} × cp.B₀,
      {x | (∀ z, 0 ≤ p.2.1 z) ∧ cp.rcn.resMod p.1 p.2 x < 0}) :=
    isPolarZero_iUnion_countable ℰ fun ⟨α, f⟩ ↦ by
      by_cases hf : ∀ z, 0 ≤ f.1 z
      · exact (IsQuasiContinuous.isPolarZero_lt_of_ae_le (IsQuasiContinuous.const ℰ 0)
          (cp.rcn.resMod_qc α f)
          ((hres_nn_ae α f hf).trans_eq (cp.rcn.resMod_ae α f).symm)).mono fun _ hx ↦ hx.2
      · rw [show {x | (∀ z, 0 ≤ f.1 z) ∧ cp.rcn.resMod α f x < 0} = ∅ by ext; simp [hf]]
        exact isPolarZero_empty ℰ
  have h3 : ℰ.IsPolarZero (⋃ p : {q : ℚ // 0 < q} × cp.B₀,
      {x | ((1 : ℚ) ≤ p.1.1 ∧ ∀ z, 0 ≤ p.2.1 z) ∧
        cp.rcn.resMod ⟨1, zero_lt_one⟩ p.2 x < cp.rcn.resMod p.1 p.2 x}) :=
    isPolarZero_iUnion_countable ℰ fun ⟨α, f⟩ ↦ by
      by_cases hcond : (1 : ℚ) ≤ α.1 ∧ ∀ z, 0 ≤ f.1 z
      · have hα : (0 : ℝ) < (α.1 : ℝ) := Rat.cast_pos.mpr α.2
        have h1le : (1 : ℝ) ≤ (α.1 : ℝ) := by exact_mod_cast hcond.1
        have hG1 := (resolvent_ae_nonneg_and_le ℰ zero_lt_one (hB_pos α f)
          (f := (ℰ.resolvent hα (toLpCc f.1) : Lp ℝ 2 m)) (hres_nn_ae α f hcond.2)
          (by filter_upwards [hres_ae_b α f] with x hx; exact (le_abs_self _).trans hx)).1
        have hle_ae : ((ℰ.resolvent hα (toLpCc f.1) : ℰ.domain) : E → ℝ) ≤ᵐ[m]
            ((ℰ.resolvent zero_lt_one (toLpCc f.1) : ℰ.domain) : E → ℝ) := by
          filter_upwards [Lp.coeFn_sub (ℰ.resolvent zero_lt_one (toLpCc f.1) : Lp ℝ 2 m)
            (ℰ.resolvent hα (toLpCc f.1) : Lp ℝ 2 m),
            Lp.coeFn_smul ((α.1 : ℝ) - 1) (ℰ.resolvent zero_lt_one
              (ℰ.resolvent hα (toLpCc f.1) : Lp ℝ 2 m) : Lp ℝ 2 m), hG1] with x hsub hsm hnn
          have hpt := congrArg (fun z : Lp ℝ 2 m ↦ (z : E → ℝ) x)
            (congrArg Subtype.val (ℰ.resolvent_identity zero_lt_one hα (toLpCc f.1)))
          rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, hsub, hsm,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpt
          nlinarith [mul_nonneg (sub_nonneg.mpr h1le) hnn]
        exact (IsQuasiContinuous.isPolarZero_lt_of_ae_le (cp.rcn.resMod_qc α f)
          (cp.rcn.resMod_qc ⟨1, zero_lt_one⟩ f)
          (((cp.rcn.resMod_ae α f).trans_le hle_ae).trans_eq
            (by simpa only [Rat.cast_one] using
              (cp.rcn.resMod_ae ⟨1, zero_lt_one⟩ f).symm))).mono fun _ hx ↦ hx.2
      · rw [show {x | ((1 : ℚ) ≤ α.1 ∧ ∀ z, 0 ≤ f.1 z) ∧
            cp.rcn.resMod ⟨1, zero_lt_one⟩ f x < cp.rcn.resMod α f x} = ∅ by ext; simp [hcond]]
        exact isPolarZero_empty ℰ
  have h4 : ℰ.IsPolarZero (⋃ p : {q : ℚ // 0 < q} × {q : ℚ // 0 < q} × cp.B₀,
      {x | (∀ z, 0 ≤ p.2.2.1 z) ∧
        Real.exp ((p.1.1 : ℝ) * (p.2.1.1 : ℝ)) * resC p.1 p.2.2 x <
          ∫ z, Option.elim z 0 (resC p.1 p.2.2) ∂(rt.p0 p.2.1 (OnePoint.some x))}) :=
    isPolarZero_iUnion_countable ℰ fun ⟨α, q, f⟩ ↦ by
      by_cases hf : ∀ z, 0 ≤ f.1 z
      · have hα : (0 : ℝ) < (α.1 : ℝ) := Rat.cast_pos.mpr α.2
        let u : ℰ.domain := ℰ.resolvent hα (toLpCc f.1)
        obtain ⟨tu, htu_qc, htu_ae⟩ := ℰ.exists_quasiContinuous_modification hReg
          ⟨(semigroup ℰ) (qToNN q) (u : Lp ℝ 2 m), (semigroup_mem_domain ℰ) _ u⟩
        have hint_p := p0_integral_bdd_qc_qe hReg rt q u (hB_pos α f).le
          (hresC_mq α f).2 (hresC_ae α f) (hresC_mq α f).1 (hresC_b α f) htu_qc htu_ae
        have hexc_p :
            ℰ.IsPolarZero {x | Real.exp ((α.1 : ℝ) * (q.1 : ℝ)) * resC α f x < tu x} := by
          refine IsQuasiContinuous.isPolarZero_lt_of_ae_le htu_qc
            (IsQuasiContinuous.smul (Real.exp ((α.1 : ℝ) * (q.1 : ℝ))) (hresC_mq α f).2) ?_
          have hexc := (resolvent_excessive ℰ) hα (qToNN q) (f := toLpCc f.1)
            (by filter_upwards [(memLp_two_of_cc (m := m) f.1).coeFn_toLp] with x h
                rw [h]; exact hf x)
          filter_upwards [htu_ae, hresC_ae α f, hexc,
            Lp.coeFn_smul (Real.exp (-((α.1 : ℝ) * (qToNN q : ℝ))))
              ((semigroup ℰ) (qToNN q) (u : Lp ℝ 2 m))] with x a b c d
          rw [a, b]
          have h3' : Real.exp (-((α.1 : ℝ) * (q.1 : ℝ))) *
              ((semigroup ℰ) (qToNN q) (u : Lp ℝ 2 m) : E → ℝ) x ≤ (u : E → ℝ) x := by
            have hq_eq : (qToNN q : ℝ) = (q.1 : ℝ) := rfl
            rw [← hq_eq]
            simpa only [d, Pi.smul_apply, smul_eq_mul, neg_mul, u] using c
          have hmul := mul_le_mul_of_nonneg_left h3' (Real.exp_pos ((α.1 : ℝ) * (q.1 : ℝ))).le
          rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
        refine (isPolarZero_union ℰ hint_p hexc_p).mono fun x hx ↦ ?_
        by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_ne_iff, not_lt] at hnot
        dsimp only [mem_ofPred_eq] at hx; rw [hnot.1] at hx; exact (not_lt_of_ge hnot.2) hx.2
      · rw [show {x | (∀ z, 0 ≤ f.1 z) ∧ Real.exp ((α.1 : ℝ) * (q.1 : ℝ)) * resC α f x <
            ∫ z, Option.elim z 0 (resC α f) ∂(rt.p0 q (OnePoint.some x))} = ∅ by ext; simp [hf]]
        exact isPolarZero_empty ℰ
  have h5 := isPolarZero_iUnion_countable ℰ fun p : {q : ℚ // 0 < q} × cp.B₀ ↦
    ℰ.isPolarZero_eq_of_ae_eq (hsgC_mq p.1 p.2).2 (cp.rcn.sgMod_qc p.1 p.2)
      ((hsgC_ae p.1 p.2).trans (cp.rcn.sgMod_ae p.1 p.2).symm)
  have h6 := isPolarZero_iUnion_countable ℰ
      fun p : {q : ℚ // 0 < q} × {q : ℚ // 0 < q} × cp.B₀ ↦ by
    let u : ℰ.domain := ⟨(semigroup ℰ) (qToNN p.1) (toLpCc p.2.2.1),
      (semigroup_mem_domain ℰ) _ ⟨toLpCc p.2.2.1, cp.dom p.2.2.1 p.2.2.2⟩⟩
    have hq_add : qToNN p.2.1 + qToNN p.1 = qToNN ⟨p.1.1 + p.2.1.1, add_pos p.1.2 p.2.1.2⟩ := by
      apply Subtype.ext; change (p.2.1.1 : ℝ) + (p.1.1 : ℝ) = ((p.1.1 + p.2.1.1 : ℚ) : ℝ)
      push_cast; ring
    have htu_ae : cp.rcn.sgMod ⟨p.1.1 + p.2.1.1, add_pos p.1.2 p.2.1.2⟩ p.2.2 =ᵐ[m]
        ((semigroup ℰ) (qToNN p.2.1) (u : Lp ℝ 2 m) : E → ℝ) := by
      have hsem : (semigroup ℰ) (qToNN p.2.1) (u : Lp ℝ 2 m) =
          (semigroup ℰ) (qToNN ⟨p.1.1 + p.2.1.1, add_pos p.1.2 p.2.1.2⟩) (toLpCc p.2.2.1) := by
        rw [← hq_add]; symm
        rw [← (semigroup ℰ).toStronglyContinuousSemigroup_apply,
          (semigroup ℰ).toStronglyContinuousSemigroup.map_add_apply,
          (semigroup ℰ).toStronglyContinuousSemigroup_apply,
          (semigroup ℰ).toStronglyContinuousSemigroup_apply]
      rw [hsem]; exact cp.rcn.sgMod_ae _ p.2.2
    exact p0_integral_bdd_qc_qe hReg rt p.2.1 u (hMf0 p.2.2) (hsgC_mq p.1 p.2.2).2
      (hsgC_ae p.1 p.2.2) (hsgC_mq p.1 p.2.2).1 (fun x ↦ by
        dsimp [sgC]; split_ifs
        · rw [abs_zero]; exact hMf0 p.2.2
        · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [hMf0 p.2.2]) (min_le_left _ _)⟩)
      (cp.rcn.sgMod_qc _ p.2.2) htu_ae
  obtain ⟨exc0, hexc0_m, hsub, hexc0_p⟩ := (exists_borel_isPolarZero_superset ℰ)
    (isPolarZero_union ℰ (isPolarZero_union ℰ (isPolarZero_union ℰ
      (isPolarZero_union ℰ (isPolarZero_union ℰ (isPolarZero_union ℰ rt.N₁_polar nestBun.bad_polar)
        h1) h2) h3) h4) (isPolarZero_union ℰ h5 h6))
  exact ⟨⟨exc0, hexc0_m, hexc0_p,
    fun _ hx ↦ hsub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))),
    nestBun, fun _ hx ↦ hsub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))),
    resC, fun α f ↦ (hresC_mq α f).1, fun α f ↦ ⟨B_res α f, (hB_pos α f).le, hresC_b α f⟩,
    fun α f x hx ↦ by
      by_contra h
      exact hx (hsub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(α, f), h⟩))))))),
    fun α f x hf hx ↦ by
      by_contra h
      exact hx (hsub (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(α, f), hf,
        not_le.mp h⟩)))))),
    fun α f x h1α hf hx ↦ by
      by_contra h
      exact hx (hsub (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(α, f), ⟨h1α, hf⟩, not_le.mp h⟩))))),
    fun α q f x hf hx ↦ by
      by_contra h
      exact hx (hsub (Or.inl (Or.inr (mem_iUnion.mpr ⟨(α, q, f), hf, not_le.mp h⟩)))),
    sgC,
    fun q f x hx ↦ by
      by_contra h
      exact hx (hsub (Or.inr (Or.inl (mem_iUnion.mpr ⟨(q, f), h⟩)))),
    fun q₁ q₂ f x hx ↦ by
      by_contra h
      exact hx (hsub (Or.inr (Or.inr (mem_iUnion.mpr ⟨(q₁, q₂, f), h⟩))))⟩⟩

end OmegaStage

/-! ### Section 2: Public Rational Transition System Structure and Existence Theorem -/

section PublicAPI

variable {E : Type u} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsFiniteMeasureOnCompacts m]

/-- Complete rational-time Markov transition semigroup on `(OnePoint E, borel (OnePoint E))`
associated with a regular symmetric Dirichlet form `ℰ`, packaging a countable regular core,
simultaneous regular core nest, properly exceptional Borel polar set `exc = ⋃ n, excSeq n`
with open capacity exhaustions `excOpen`, bounded Borel equilibrium potentials `nestPot` and
`excPot`, bounded Borel resolvent versions `resBorel`, and Markov transition kernels `kernel`
satisfying Chapman–Kolmogorov, `m`-symmetry, invariance of `excᶜ`, and the supermedian
inequalities. -/
structure RationalTransitionSemigroup (ℰ : SymmetricDirichletForm m) where
  /-- Countable uniformly dense regular core `B₀ ⊆ C_c(E, ℝ) ∩ ℰ.domain`. -/
  core : Set C_c(E, ℝ)
  /-- Countability of `core`. -/
  core_countable : core.Countable
  /-- Membership of `0` in `core`. -/
  core_zero : (0 : C_c(E, ℝ)) ∈ core
  /-- Every core function embeds into `ℰ.domain`. -/
  core_mem_domain : ∀ f ∈ core, (memLp_two_of_cc (m := m) f).toLp (f : E → ℝ) ∈ ℰ.domain
  /-- Uniform density of `core` in `C_c(E, ℝ)`. -/
  core_dense : ∀ (g : C_c(E, ℝ)) (ε : ℝ), 0 < ε → ∃ f ∈ core, ∀ x : E, |f x - g x| < ε
  /-- Closure of `core` under algebraic and lattice operations. -/
  core_closed_ops : ∀ f ∈ core, ∀ g ∈ core,
    f + g ∈ core ∧ f - g ∈ core ∧ f * g ∈ core ∧ f ⊔ g ∈ core ∧ f ⊓ g ∈ core
  /-- Closure of `core` under rational scalar multiplication. -/
  core_closed_smul : ∀ (q : ℚ) (f : C_c(E, ℝ)), f ∈ core → (q : ℝ) • f ∈ core
  /-- Simultaneous regular core nest for `core`. -/
  rcn : RegularCoreNest ℰ core
  /-- Properly exceptional Borel polar set `N = ⋃ n, N_n ⊆ E`. -/
  exc : Set E
  /-- Borel measurability of `exc`. -/
  exc_measurable : MeasurableSet exc
  /-- Zero capacity of `exc`. -/
  exc_polar : ℰ.IsPolarZero exc
  /-- Density of the non-exceptional set `excᶜ` in `E`. -/
  exc_compl_dense : Dense excᶜ
  /-- Exhausting chain `excSeq : ℕ → Set E` with `exc = ⋃ n, excSeq n`. -/
  excSeq : ℕ → Set E
  /-- Union characterization `exc = ⋃ n, excSeq n`. -/
  exc_eq_iUnion : exc = ⋃ n, excSeq n
  /-- Open supersets `excOpen n k ⊇ excSeq n` of capacity `< 8⁻¹ ^ k`. -/
  excOpen : ℕ → ℕ → Set E
  /-- Openness of each `excOpen n k`. -/
  isOpen_excOpen : ∀ n k, IsOpen (excOpen n k)
  /-- Antitonicity of `excOpen n`. -/
  antitone_excOpen : ∀ n, Antitone (excOpen n)
  /-- Containment `excSeq n ⊆ excOpen n k`. -/
  excSeq_subset_excOpen : ∀ n k, excSeq n ⊆ excOpen n k
  /-- Geometric capacity bound `ℰ.cap (excOpen n k) < 8⁻¹ ^ k`. -/
  cap_excOpen_lt : ∀ n k, ℰ.cap (excOpen n k) < (8 : ℝ≥0∞)⁻¹ ^ k
  /-- Bounded Borel-measurable equilibrium potential modifications for `rcn.nest k`. -/
  nestPot : ℕ → E → ℝ
  /-- Bounded Borel-measurable equilibrium potential modifications for `excOpen n k`. -/
  excPot : ℕ → ℕ → E → ℝ
  /-- Borel measurability of `nestPot k`. -/
  nestPot_measurable : ∀ k, Measurable (nestPot k)
  /-- Borel measurability of `excPot n k`. -/
  excPot_measurable : ∀ n k, Measurable (excPot n k)
  /-- Pointwise `[0, 1]` bounds on `nestPot`. -/
  nestPot_bounds : ∀ k x, 0 ≤ nestPot k x ∧ nestPot k x ≤ 1
  /-- Pointwise `[0, 1]` bounds on `excPot`. -/
  excPot_bounds : ∀ n k x, 0 ≤ excPot n k x ∧ excPot n k x ≤ 1
  /-- `nestPot k` equals `1` on `rcn.nest k \ exc`. -/
  nestPot_eq_one : ∀ k x, x ∈ rcn.nest k → x ∉ exc → nestPot k x = 1
  /-- `excPot n k` equals `1` on `excOpen n k \ exc`. -/
  excPot_eq_one : ∀ n k x, x ∈ excOpen n k → x ∉ exc → excPot n k x = 1
  /-- Pointwise convergence `nestPot k x → 0` on `excᶜ`. -/
  nestPot_tendsto_zero : ∀ x, x ∉ exc → Tendsto (fun k ↦ nestPot k x) atTop (𝓝 0)
  /-- Pointwise convergence `excPot n k x → 0` on `excᶜ`. -/
  excPot_tendsto_zero : ∀ n x, x ∉ exc → Tendsto (fun k ↦ excPot n k x) atTop (𝓝 0)
  /-- Borel-measurable bounded versions `resBorel α f : E → ℝ` agreeing with `rcn.resMod α f`
  on `excᶜ`. -/
  resBorel : {q : ℚ // 0 < q} → core → E → ℝ
  /-- Borel measurability of `resBorel α f`. -/
  resBorel_measurable : ∀ α f, Measurable (resBorel α f)
  /-- Agreement of `resBorel α f` with `rcn.resMod α f` on `excᶜ`. -/
  resBorel_eq_on_compl : ∀ α f x, x ∉ exc → resBorel α f x = rcn.resMod α f x
  /-- Positivity of `resBorel α f` for nonnegative `f`. -/
  resBorel_nonneg_of_nonneg : ∀ α (f : core), (∀ x, 0 ≤ f.1 x) → ∀ x, 0 ≤ resBorel α f x
  /-- Uniform boundedness of `resBorel α f`. -/
  resBorel_bdd : ∀ α (f : core), ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |resBorel α f x| ≤ M
  /-- Monotonicity `resBorel α f ≤ resBorel 1 f` on `excᶜ` for `1 ≤ α` and `0 ≤ f`. -/
  resBorel_le_one_of_ge_one : ∀ (α : {q : ℚ // 0 < q}) (f : core),
    (1 : ℚ) ≤ α.1 → (∀ x, 0 ≤ f.1 x) → ∀ x, x ∉ exc →
    resBorel α f x ≤ resBorel ⟨1, zero_lt_one⟩ f x
  /-- Final rational Markov transition kernels on `(OnePoint E, borel (OnePoint E))`
  with traps on `(OnePoint.some '' exc) ∪ {OnePoint.infty}`. -/
  kernel : {q : ℚ // 0 < q} →
    @Kernel (OnePoint E) (OnePoint E) (borel (OnePoint E)) (borel (OnePoint E))
  /-- Each `kernel q` is a Markov kernel. -/
  isMarkovKernel : ∀ q, @IsMarkovKernel (OnePoint E) (OnePoint E) (borel _) (borel _) (kernel q)
  /-- The cemetery state `OnePoint.infty` is absorbing. -/
  kernel_infty : ∀ q, kernel q OnePoint.infty = @Measure.dirac (OnePoint E) (borel _) OnePoint.infty
  /-- Every point of `exc` is an absorbing trap for `kernel q`. -/
  kernel_trap_exc : ∀ q x, x ∈ exc →
    kernel q (OnePoint.some x) = @Measure.dirac (OnePoint E) (borel _) (OnePoint.some x)
  /-- Proper exceptionality: transitions from `excᶜ` assign zero mass to `exc`. -/
  kernel_invariant_compl_exc : ∀ q x, x ∉ exc →
    kernel q (OnePoint.some x) (OnePoint.some '' exc) = 0
  /-- Action of `kernel q` on core functions equals `rcn.sgMod q` on `excᶜ`. -/
  kernel_integral_core : ∀ q (f : core) x, x ∉ exc →
    ∫ y, Option.elim y 0 (f.1 : E → ℝ) ∂(kernel q (OnePoint.some x)) = rcn.sgMod q f x
  /-- Rational Chapman–Kolmogorov semigroup identity. -/
  kernel_chapman_kolmogorov : ∀ q₁ q₂ : {q : ℚ // 0 < q},
    @Kernel.comp (OnePoint E) (OnePoint E) (OnePoint E) (borel _) (borel _) (borel _)
      (kernel q₁) (kernel q₂) = kernel ⟨q₁.1 + q₂.1, add_pos q₁.2 q₂.2⟩
  /-- `m`-symmetry of `kernel q`. -/
  kernel_symmetric : ∀ (q : {q : ℚ // 0 < q}) {f g : E → ℝ≥0∞}, Measurable f → Measurable g →
    ∫⁻ x : E, f x * ∫⁻ y : OnePoint E, Option.elim y 0 g ∂(kernel q (OnePoint.some x)) ∂m =
      ∫⁻ x : E, g x * ∫⁻ y : OnePoint E, Option.elim y 0 f ∂(kernel q (OnePoint.some x)) ∂m
  /-- Supermedian inequality for `resBorel α f` on `(OnePoint.some '' exc)ᶜ`. -/
  resBorel_supermedian : ∀ (α q : {q : ℚ // 0 < q}) (f : core), (∀ x, 0 ≤ f.1 x) →
    ∀ y ∈ (OnePoint.some '' exc)ᶜ,
      ∫ z, Option.elim z 0 (resBorel α f) ∂(kernel q y) ≤
        Real.exp ((α.1 : ℝ) * (q.1 : ℝ)) * Option.elim y 0 (resBorel α f)
  /-- Supermedian inequality for `nestPot k` on `(OnePoint.some '' exc)ᶜ`. -/
  nestPot_supermedian : ∀ (k : ℕ) (q : {q : ℚ // 0 < q}),
    ∀ y ∈ (OnePoint.some '' exc)ᶜ,
      ∫ z, Option.elim z 0 (nestPot k) ∂(kernel q y) ≤
        Real.exp (q.1 : ℝ) * Option.elim y 0 (nestPot k)
  /-- Supermedian inequality for `excPot n k` on `(OnePoint.some '' exc)ᶜ`. -/
  excPot_supermedian : ∀ (n k : ℕ) (q : {q : ℚ // 0 < q}),
    ∀ y ∈ (OnePoint.some '' exc)ᶜ,
      ∫ z, Option.elim z 0 (excPot n k) ∂(kernel q y) ≤
        Real.exp (q.1 : ℝ) * Option.elim y 0 (excPot n k)
  /-- Containment `⋂ k, rcn.nest k ⊆ exc`. -/
  iInter_nest_subset_exc : (⋂ k, rcn.nest k) ⊆ exc

/-- Simp lemma for the absorbing cemetery state of `RationalTransitionSemigroup.kernel`. -/
@[simp] theorem RationalTransitionSemigroup.kernel_infty_apply {ℰ : SymmetricDirichletForm m}
    (rts : RationalTransitionSemigroup ℰ) (q : {q : ℚ // 0 < q}) :
    rts.kernel q OnePoint.infty = @Measure.dirac (OnePoint E) (borel _) OnePoint.infty :=
  rts.kernel_infty q

/-- Every regular symmetric Dirichlet form on a locally compact, Hausdorff, second-countable space
with a Radon-finite positive open-measure admits a complete rational-time Markov transition
semigroup on `(OnePoint E, borel (OnePoint E))`. -/
theorem exists_rationalTransitionSemigroup
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] [m.IsOpenPosMeasure]
    (ℰ : SymmetricDirichletForm m) (hReg : ℰ.IsRegular) :
    Nonempty (RationalTransitionSemigroup ℰ) := by
  classical
  obtain ⟨B₀, hB₀_c, hB₀_0, hB₀_dom, hB₀_den, hB₀_ops, hB₀_sm, hB₀_cut, hB₀_m1⟩ :=
    (exists_countable_regularCore ℰ) hReg
  obtain ⟨rcn⟩ := (exists_regularCoreNest ℰ) hReg hB₀_c hB₀_dom
  obtain ⟨rt⟩ := exists_rawRationalKernel
    ⟨B₀, hB₀_c, hB₀_0, hB₀_dom, hB₀_den, hB₀_ops, hB₀_sm, hB₀_cut, hB₀_m1, rcn⟩
  obtain ⟨s0⟩ := exists_stageZero hReg rt
  have hstep : ∀ s : ExcStage rt, ∃ s' : ExcStage rt, s.B ⊆ s'.B ∧ s.bundle.bad ⊆ s'.B ∧
      ∀ q, {x | rt.p0 q (OnePoint.some x) (OnePoint.some '' s.B) ≠ 0} ⊆ s'.B := fun s ↦ by
    obtain ⟨B', hB'm, hB'sub, hB'p⟩ := (exists_borel_isPolarZero_superset ℰ)
      (isPolarZero_union ℰ (isPolarZero_union ℰ s.B_polar s.bundle.bad_polar)
        (isPolarZero_iUnion_countable ℰ fun q ↦ p0_polar_invariant_qe hReg rt q s.B_polar))
    obtain ⟨⟨s', hs'⟩⟩ := mkExcStage hReg rt B' hB'm hB'p
    exact ⟨s', hs'.symm ▸ fun _ h ↦ hB'sub (.inl (.inl h)),
      hs'.symm ▸ fun _ h ↦ hB'sub (.inl (.inr h)),
      fun q _ h ↦ hs'.symm ▸ hB'sub (.inr (mem_iUnion.mpr ⟨q, h⟩))⟩
  obtain ⟨⟨stage0, hstage0⟩⟩ := mkExcStage hReg rt s0.exc0 s0.exc0_meas s0.exc0_polar
  choose nextStage _ hnext_bad hnext_inv using hstep
  let stage : ℕ → ExcStage rt := Nat.rec stage0 fun _ s ↦ nextStage s
  let excSeq : ℕ → Set E := fun n ↦ (stage n).B; let exc : Set E := ⋃ n, excSeq n
  have hexc_m : MeasurableSet exc := MeasurableSet.iUnion fun n ↦ (stage n).B_meas
  have hexc_p : ℰ.IsPolarZero exc := isPolarZero_iUnion_countable ℰ fun n ↦ (stage n).B_polar
  have hexc_dense : Dense excᶜ := dense_iff_inter_open.mpr fun U hUo hUne ↦ by
    by_contra h
    have hUsub : U ⊆ exc := fun x hx ↦ not_not.mp fun hxc ↦ h ⟨x, hx, hxc⟩
    exact ℰ.open_nonempty_not_isPolarZero hUo hUne (hexc_p.mono hUsub)
  have hexc0_sub : s0.exc0 ⊆ exc := fun _ hx ↦
    mem_iUnion.mpr ⟨0, by change _ ∈ stage0.B; rwa [hstage0]⟩
  have hN₁_sub : rt.N₁ ⊆ exc := fun _ hx ↦ hexc0_sub (s0.N₁_sub hx)
  have hnestBad_sub : s0.nestBun.bad ⊆ exc := fun _ hx ↦ hexc0_sub (s0.nestBad_sub hx)
  have hstage_bad : ∀ n, (stage n).bundle.bad ⊆ exc := fun n _ hx ↦
    mem_iUnion.mpr ⟨n + 1, hnext_bad (stage n) hx⟩
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have _ : ∀ q', IsMarkovKernel (rt.p0 q') := rt.isMarkov
  let kernel : {q : ℚ // 0 < q} → Kernel (OnePoint E) (OnePoint E) := fun q ↦
    Kernel.piecewise ((measurableSet_onePoint_some_image_iff (E := E)).mpr hexc_m)
      Kernel.id (rt.p0 q)
  have hker_infty : ∀ q, kernel q OnePoint.infty = Measure.dirac OnePoint.infty := fun q ↦ by
    have hn : (OnePoint.infty : OnePoint E) ∉ OnePoint.some '' exc :=
      fun ⟨x, _, hx⟩ ↦ OnePoint.coe_ne_infty x hx
    simp only [kernel, Kernel.piecewise_apply, hn, ↓reduceIte]; exact rt.infty q
  have hker_trap : ∀ q x, x ∈ exc →
      kernel q (OnePoint.some x) = Measure.dirac (OnePoint.some x) := fun q x hx ↦ by
    simp only [kernel, Kernel.piecewise_apply, mem_image_of_mem _ hx, ↓reduceIte, Kernel.id_apply]
  have hker_compl : ∀ q x, x ∉ exc → kernel q (OnePoint.some x) = rt.p0 q (OnePoint.some x) :=
    fun q x hx ↦ by
      have hn : (OnePoint.some x : OnePoint E) ∉ OnePoint.some '' exc :=
        fun ⟨_, hz, hzx⟩ ↦ hx (Option.some_injective E hzx ▸ hz)
      simp only [kernel, Kernel.piecewise_apply, hn, ↓reduceIte]
  have hker_inv : ∀ q x, x ∉ exc →
      kernel q (OnePoint.some x) (OnePoint.some '' exc) = 0 := fun q x hx ↦ by
    rw [hker_compl q x hx,
      show OnePoint.some '' exc = ⋃ n, OnePoint.some '' excSeq n from image_iUnion]
    refine le_antisymm ((measure_iUnion_le _).trans ?_) bot_le
    have h0 : ∀ n, rt.p0 q (OnePoint.some x) (OnePoint.some '' excSeq n) = 0 := fun n ↦ by
      by_contra hne; exact hx (mem_iUnion.mpr ⟨n + 1, hnext_inv (stage n) q hne⟩)
    simp [h0]
  have hae_compl : ∀ q x, x ∉ exc →
      ∀ᵐ y ∂(rt.p0 q (OnePoint.some x)), y ∉ OnePoint.some '' exc := fun q x hx ↦ by
    rw [ae_iff]; change (rt.p0 q (OnePoint.some x)) {y | ¬y ∉ OnePoint.some '' exc} = 0
    simp only [not_not]; rw [← hker_compl q x hx]; exact hker_inv q x hx
  have hsup_lift : ∀ {q : {q : ℚ // 0 < q}} {c : ℝ} {f₁ f₂ : E → ℝ},
      (∀ z, z ∉ exc → f₁ z = f₂ z) →
      (∀ x, x ∉ exc → ∫ z, Option.elim z 0 f₂ ∂(rt.p0 q (OnePoint.some x)) ≤ c * f₂ x) →
      ∀ y ∈ (OnePoint.some '' exc)ᶜ,
        ∫ z, Option.elim z 0 f₁ ∂(kernel q y) ≤ c * Option.elim y 0 f₁ := by
    intro q c f₁ f₂ heq hle y hy; cases y with
    | infty => rw [hker_infty, integral_dirac, option_elim_infty, mul_zero]
    | coe x =>
      have hxE : x ∉ exc := fun hx ↦ hy (mem_image_of_mem _ hx)
      rw [hker_compl q x hxE, option_elim_some, heq x hxE]
      refine (integral_congr_ae ?_).trans_le (hle x hxE)
      filter_upwards [hae_compl q x hxE] with z hz
      cases z with | infty => rfl | coe w => exact heq w fun hw ↦ hz (mem_image_of_mem _ hw)
  let nestPot : ℕ → E → ℝ := fun k x ↦ if x ∈ exc then 0 else s0.nestBun.pot k x
  let excPot : ℕ → ℕ → E → ℝ := fun n k x ↦ if x ∈ exc then 0 else (stage n).bundle.pot k x
  let resBorel : {q : ℚ // 0 < q} → B₀ → E → ℝ := fun α f x ↦
    if x ∈ exc then 0 else rcn.resMod α f x
  have hresB_eq : ∀ α f x, x ∉ exc → resBorel α f x = s0.resC α f x := fun α f x hx ↦ by
    simp only [resBorel, hx, ↓reduceIte]
    exact (s0.resC_eq α f x fun h ↦ hx (hexc0_sub h)).symm
  have hresB_m : ∀ α f, Measurable (resBorel α f) := fun α f ↦ by
    rw [show resBorel α f = fun x ↦ if x ∈ exc then 0 else s0.resC α f x by
      ext x; by_cases hx : x ∈ exc <;> [simp [resBorel, hx]; simp [hx, hresB_eq α f x hx]]]
    exact Measurable.ite hexc_m measurable_const (s0.resC_meas α f)
  refine ⟨⟨B₀, hB₀_c, hB₀_0, hB₀_dom, hB₀_den, hB₀_ops, hB₀_sm, rcn, exc, hexc_m, hexc_p,
    hexc_dense, excSeq, rfl, fun n ↦ (stage n).W, fun n ↦ (stage n).W_open,
    fun n ↦ (stage n).W_anti,
    fun n ↦ (stage n).B_sub_W, fun n ↦ (stage n).W_cap, nestPot, excPot,
    fun k ↦ Measurable.ite hexc_m measurable_const (s0.nestBun.pot_meas k),
    fun n k ↦ Measurable.ite hexc_m measurable_const ((stage n).bundle.pot_meas k),
    fun k x ↦ by
      dsimp [nestPot]; split_ifs <;>
        [exact ⟨le_rfl, zero_le_one⟩; exact s0.nestBun.pot_bounds k x],
    fun n k x ↦ by
      dsimp [excPot]; split_ifs <;>
        [exact ⟨le_rfl, zero_le_one⟩; exact (stage n).bundle.pot_bounds k x],
    fun k x hxW hxE ↦ by
      simp [nestPot, hxE, s0.nestBun.pot_eq_one k x hxW fun h ↦ hxE (hnestBad_sub h)],
    fun n k x hxW hxE ↦ by
      simp [excPot, hxE, (stage n).bundle.pot_eq_one k x hxW fun h ↦ hxE (hstage_bad n h)],
    fun x hxE ↦ by
      simpa only [nestPot, hxE, ↓reduceIte] using
        s0.nestBun.pot_tendsto_zero x fun h ↦ hxE (hnestBad_sub h),
    fun n x hxE ↦ by
      simpa only [excPot, hxE, ↓reduceIte] using
        (stage n).bundle.pot_tendsto_zero x fun h ↦ hxE (hstage_bad n h),
    resBorel, hresB_m, fun α f x hxE ↦ by simp [resBorel, hxE],
    fun α f hf x ↦ by
      dsimp [resBorel]; split_ifs with h <;>
        [exact le_rfl; exact s0.res_nn α f x hf fun h' ↦ h (hexc0_sub h')],
    fun α f ↦ by
      obtain ⟨M, hM0, hM⟩ := s0.resC_bdd α f
      exact ⟨M, hM0, fun x ↦ by
        by_cases h : x ∈ exc <;>
          [simp [resBorel, h, hM0]; (rw [hresB_eq α f x h]; exact hM x)]⟩,
    fun α f hα1 hf x hxE ↦ by
      simp only [resBorel, hxE, ↓reduceIte]
      exact s0.res_le1 α f x hα1 hf fun h ↦ hxE (hexc0_sub h),
    kernel, fun _ ↦ inferInstance, hker_infty, hker_trap, hker_inv,
    fun q f x hxE ↦ by
      rw [hker_compl q x hxE]; exact rt.integral_core q f x fun h ↦ hxE (hN₁_sub h),
    ?_, ?_,
    fun α q f hf ↦ hsup_lift (hresB_eq α f) fun x hx ↦
      s0.res_sup α q f x hf fun h ↦ hx (hexc0_sub h),
    fun k q ↦ hsup_lift (fun _ hz ↦ by simp [nestPot, hz]) fun x hx ↦
      s0.nestBun.pot_supermedian k q x fun h ↦ hx (hnestBad_sub h),
    fun n k q ↦ hsup_lift (fun _ hz ↦ by simp [excPot, hz]) fun x hx ↦
      (stage n).bundle.pot_supermedian k q x fun h ↦ hx (hstage_bad n h),
    fun _ hx ↦ hN₁_sub (rt.iInter_nest_sub hx)⟩⟩
  · intro q₁ q₂; ext y : 1; cases y with
    | infty =>
      rw [Kernel.comp_apply, hker_infty q₂, Measure.dirac_bind (kernel q₁).measurable,
        hker_infty q₁, hker_infty]
    | coe x =>
      by_cases hxE : x ∈ exc
      · rw [Kernel.comp_apply, hker_trap q₂ x hxE, Measure.dirac_bind (kernel q₁).measurable,
          hker_trap q₁ x hxE, hker_trap _ x hxE]
      · refine ext_prob_onePoint_of_integral_core hB₀_0 hB₀_den
          (fun f hf g hg ↦ (hB₀_ops f hf g hg).2.2.2.1) hB₀_cut hB₀_m1
          (IsMarkovKernel.isProbabilityMeasure _) (IsMarkovKernel.isProbabilityMeasure _) fun f ↦ ?_
        rw [Kernel.integral_comp (integrable_option_elim_cc _ f.1),
          hker_compl q₂ x hxE,
          hker_compl ⟨q₁.1 + q₂.1, add_pos q₁.2 q₂.2⟩ x hxE,
          rt.integral_core ⟨q₁.1 + q₂.1, add_pos q₁.2 q₂.2⟩ f x fun h ↦ hxE (hN₁_sub h),
          ← s0.ck_eq q₁ q₂ f x fun h ↦ hxE (hexc0_sub h)]
        refine integral_congr_ae ?_
        filter_upwards [hae_compl q₂ x hxE] with z hz; cases z with
        | infty => rw [hker_infty, integral_dirac, option_elim_infty, option_elim_infty]
        | coe w =>
          have hwE : w ∉ exc := fun hw ↦ hz (mem_image_of_mem _ hw)
          rw [hker_compl q₁ w hwE, rt.integral_core q₁ f w fun h ↦ hwE (hN₁_sub h),
            option_elim_some, s0.sgC_eq q₁ f w fun h ↦ hwE (hexc0_sub h)]
  · intro q f g hf hg
    have haeE := ae_notMem_of_isPolarZero ℰ hexc_p
    have hcongr : ∀ {u v : E → ℝ≥0∞},
        ∫⁻ x : E, u x * ∫⁻ y : OnePoint E, Option.elim y 0 v ∂(kernel q (OnePoint.some x)) ∂m =
        ∫⁻ x : E, u x * ∫⁻ y : OnePoint E, Option.elim y 0 v ∂(rt.p0 q (OnePoint.some x)) ∂m :=
      fun {_ _} ↦ lintegral_congr_ae (by filter_upwards [haeE] with x hx; rw [hker_compl q x hx])
    rw [hcongr, hcongr]; exact p0_symmetric rt q hf hg

end PublicAPI

end PaperLib.ProbabilityTheory.SymmetricDirichletForm
