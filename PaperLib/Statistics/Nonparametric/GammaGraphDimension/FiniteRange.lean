/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.GammaGraphDimension.Basic
public import PaperLib.Probability.EmpiricalProcess.Shattering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.Probability.EmpiricalProcess.RealizableVC

/-!
# Disagreement-Set VC Correspondence and Finite-Range Regression Learnability

This module establishes the disagreement-set Vapnik–Chervonenkis correspondence for the
multiclass graph dimension, empty-set insertion VC stability, and realizable PAC learnability
under both absolute and squared losses for countable-domain finite-range regression classes
having finite $\gamma$-graph dimension below the minimum value gap, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Statistics.disagreementSet`: the disagreement set
  `E_h = {(x, y) ∈ 𝒳 × 𝒴 : h x ≠ y}`.
* `PaperLib.Statistics.disagreementClass`: the disagreement-set family
  `𝒞_err(ℋ) = {E_h : h ∈ ℋ} ⊆ 𝒫(𝒳 × 𝒴)`.

## Main results

* `PaperLib.Statistics.shattersSet_disagreementClass_imp`,
  `PaperLib.Statistics.multiclassGraphShatters_imp_shattersSet_disagreementClass`,
  `PaperLib.Statistics.multiclassGraphDim_le_iff_hasVCDimLe_disagreementClass`: exact
  correspondence between multiclass graph dimension $\mathrm{Gdim}(\mathcal{H})$ and the
  Vapnik–Chervonenkis dimension of $\mathcal{C}_{\mathrm{err}}(\mathcal{H})$.
* `PaperLib.Statistics.hasVCDimLe_insert_empty`: inserting $\emptyset$ increases VC dimension
  by at most $1$.
* `PaperLib.Statistics.isRealizablePACLearnable_of_finite_range`: realizable PAC learnability
  under both absolute and squared losses for countable-domain finite-range classes with finite
  $\gamma$-graph dimension at a scale below the minimum value gap.

## References

* A. Blumer, A. Ehrenfeucht, D. Haussler, and M. K. Warmuth, *Learnability and the
  Vapnik-Chervonenkis dimension*, J. Assoc. Comput. Mach. **36** (1989), no. 4, 929–965,
  `doi:10.1145/76359.76371`.
* V. N. Vapnik and A. Ya. Chervonenkis, *On the Uniform Convergence of Relative Frequencies of
  Events to Their Probabilities*, Theory Probab. Appl. **16** (1971), no. 2, 264–280,
  `doi:10.1137/1116025`.
* B. K. Natarajan, *On learning sets and functions*, Machine Learning **4** (1989), no. 1, 67–97,
  `doi:10.1007/BF00114804`.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press, 2014, `doi:10.1017/CBO9781107298019`,
  `ISBN 978-1-107-05713-5`.

## Tags

graph dimension, VC dimension, realizable PAC learning, finite-range regression
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace PaperLib.Statistics

section FiniteRange

universe u v

/-- Disagreement set $E_h = \{(x, y) \in \mathcal{X} \times \mathcal{Y} : h(x) \neq y\}$. -/
def disagreementSet {𝒳 : Type u} {𝒴 : Type v} (h : 𝒳 → 𝒴) : Set (𝒳 × 𝒴) :=
  {p : 𝒳 × 𝒴 | h p.fst ≠ p.snd}

/-- Membership characterization for `PaperLib.Statistics.disagreementSet`. -/
@[simp] theorem mem_disagreementSet_iff {𝒳 : Type u} {𝒴 : Type v}
    (h : 𝒳 → 𝒴) (p : 𝒳 × 𝒴) :
    p ∈ disagreementSet h ↔ h p.fst ≠ p.snd :=
  Iff.rfl

/-- Disagreement-set family $\mathcal{C}_{\mathrm{err}}(\mathcal{H}) = \{E_h : h \in \mathcal{H}\}
\subseteq \mathcal{P}(\mathcal{X} \times \mathcal{Y})$. -/
def disagreementClass {𝒳 : Type u} {𝒴 : Type v} (ℋ : Set (𝒳 → 𝒴)) : Set (Set (𝒳 × 𝒴)) :=
  disagreementSet '' ℋ

/-- Membership characterization for `PaperLib.Statistics.disagreementClass`. -/
theorem mem_disagreementClass_iff {𝒳 : Type u} {𝒴 : Type v}
    {ℋ : Set (𝒳 → 𝒴)} {E : Set (𝒳 × 𝒴)} :
    E ∈ disagreementClass ℋ ↔ ∃ h ∈ ℋ, disagreementSet h = E :=
  Iff.rfl

/-- If $U \subseteq \mathcal{X} \times \mathcal{Y}$ is VC-shattered by
$\mathcal{C}_{\mathrm{err}}(\mathcal{H})$, then $\pi_1|_U$ is injective and $\pi_1(U)$ is
multiclass graph shattered by $\mathcal{H}$. -/
theorem shattersSet_disagreementClass_imp {𝒳 : Type u} {𝒴 : Type v}
    {ℋ : Set (𝒳 → 𝒴)} {U : Set (𝒳 × 𝒴)}
    (hU : ShattersSet (disagreementClass ℋ) U) :
    Set.InjOn Prod.fst U ∧ MulticlassGraphShatters ℋ (Prod.fst '' U) := by
  obtain ⟨_, ⟨h0, hh0, rfl⟩, h0_empty⟩ := hU (empty_subset U)
  have h0_eq : ∀ p ∈ U, h0 p.fst = p.snd := by
    intro p hpU
    by_contra hne
    have hp_inter : p ∈ U ∩ disagreementSet h0 := ⟨hpU, hne⟩
    rw [h0_empty] at hp_inter
    exact hp_inter
  have hinj : Set.InjOn Prod.fst U := by
    intro p hp q hq hpq
    ext
    · exact hpq
    · rw [← h0_eq p hp, ← h0_eq q hq, hpq]
  refine ⟨hinj, h0, fun B hB ↦ ?_⟩
  let T : Set (𝒳 × 𝒴) := (fun x ↦ (x, h0 x)) '' B
  have hTU : T ⊆ U := by
    rintro _ ⟨x, hxB, rfl⟩
    obtain ⟨p, hpU, rfl⟩ := hB hxB
    simpa [h0_eq p hpU] using hpU
  obtain ⟨_, ⟨hB_hyp, hhB_hyp, rfl⟩, hB_eq⟩ := hU hTU
  refine ⟨hB_hyp, hhB_hyp, fun x hx ↦ ?_, fun x hxB ↦ ?_⟩
  · obtain ⟨p, hpU, rfl⟩ := hx.1
    have hnot : (p.fst, h0 p.fst) ∉ T := by
      rintro ⟨x, hxB, hx_eq⟩
      have hx_fst : x = p.fst := congrArg Prod.fst hx_eq
      exact hx.2 (hx_fst ▸ hxB)
    have hpU' : (p.fst, h0 p.fst) ∈ U := by simpa [h0_eq p hpU] using hpU
    by_contra hne
    have hmem : (p.fst, h0 p.fst) ∈ U ∩ disagreementSet hB_hyp := ⟨hpU', hne⟩
    rw [hB_eq] at hmem
    exact hnot hmem
  · have hmem : (x, h0 x) ∈ U ∩ disagreementSet hB_hyp := by
      rw [hB_eq]
      exact ⟨x, hxB, rfl⟩
    exact hmem.2

/-- If $W \subseteq \mathcal{X}$ is multiclass graph shattered by $\mathcal{H}$ with witness
$f : \mathcal{X} \to \mathcal{Y}$, then $\{(x, f(x)) : x \in W\}$ is VC-shattered by
$\mathcal{C}_{\mathrm{err}}(\mathcal{H})$. -/
theorem multiclassGraphShatters_imp_shattersSet_disagreementClass {𝒳 : Type u} {𝒴 : Type v}
    {ℋ : Set (𝒳 → 𝒴)} {W : Set 𝒳} {f : 𝒳 → 𝒴}
    (hf : ∀ B : Set 𝒳, B ⊆ W → ∃ h ∈ ℋ, (∀ x ∈ W \ B, h x = f x) ∧ (∀ x ∈ B, h x ≠ f x)) :
    ShattersSet (disagreementClass ℋ) ((fun x ↦ (x, f x)) '' W) := by
  intro T hT
  let B : Set 𝒳 := Prod.fst '' T
  have hBW : B ⊆ W := by
    rintro _ ⟨p, hpT, rfl⟩
    obtain ⟨x, hxW, rfl⟩ := hT hpT
    exact hxW
  obtain ⟨h, hh, heq, hne⟩ := hf B hBW
  refine ⟨disagreementSet h, ⟨h, hh, rfl⟩, ?_⟩
  ext p
  constructor
  · rintro ⟨⟨x, hxW, rfl⟩, hx_dis⟩
    have hxB : x ∈ B := by
      by_contra hxB
      exact hx_dis (heq x ⟨hxW, hxB⟩)
    obtain ⟨q, hqT, hqx⟩ := hxB
    obtain ⟨x', _, rfl⟩ := hT hqT
    have hxx' : x' = x := hqx
    subst hxx'
    exact hqT
  · intro hpT
    obtain ⟨x, hxW, rfl⟩ := hT hpT
    refine ⟨⟨x, hxW, rfl⟩, ?_⟩
    exact hne x ⟨(x, f x), hpT, rfl⟩

/-- Exact equivalence $\mathrm{Gdim}(\mathcal{H}) \le d \iff
\mathrm{VCdim}(\mathcal{C}_{\mathrm{err}}(\mathcal{H})) \le d$. -/
theorem multiclassGraphDim_le_iff_hasVCDimLe_disagreementClass {𝒳 : Type u} {𝒴 : Type v}
    (ℋ : Set (𝒳 → 𝒴)) (d : ℕ) :
    multiclassGraphDim ℋ ≤ (d : ℕ∞) ↔ HasVCDimLe (disagreementClass ℋ) d := by
  classical
  rw [multiclassGraphDim_le_iff, hasVCDimLe_iff]
  constructor
  · intro hmg U hUcard hUshat
    obtain ⟨hinj, hmg_shat⟩ := shattersSet_disagreementClass_imp hUshat
    let W : Finset 𝒳 := U.image Prod.fst
    have hW_coe : (W : Set 𝒳) = Prod.fst '' (U : Set (𝒳 × 𝒴)) := by simp [W]
    have hW_card : W.card = d + 1 := by
      rw [← hUcard]
      exact Finset.card_image_of_injOn hinj
    have hW_le := hmg W (hW_coe ▸ hmg_shat)
    omega
  · intro hvc W ⟨f, hf⟩
    by_contra hlt
    have hgt : d + 1 ≤ W.card := by omega
    obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hgt
    have hf' : ∀ B : Set 𝒳, B ⊆ (W' : Set 𝒳) →
        ∃ h ∈ ℋ, (∀ x ∈ (W' : Set 𝒳) \ B, h x = f x) ∧ (∀ x ∈ B, h x ≠ f x) := by
      intro B hBW'
      obtain ⟨h, hh, h1, h2⟩ := hf B (hBW'.trans (Finset.coe_subset.mpr hW'sub))
      exact ⟨h, hh, fun x hx ↦ h1 x ⟨hW'sub hx.1, hx.2⟩, h2⟩
    let U : Finset (𝒳 × 𝒴) := W'.image fun x ↦ (x, f x)
    have hU_coe : (U : Set (𝒳 × 𝒴)) = (fun x ↦ (x, f x)) '' (W' : Set 𝒳) := by simp [U]
    have hinj : Function.Injective (fun x : 𝒳 ↦ (x, f x)) := fun _ _ h ↦ congrArg Prod.fst h
    have hU_card : U.card = d + 1 := by
      rw [Finset.card_image_of_injective W' hinj, hW'card]
    have hU_shat : ShattersSet (disagreementClass ℋ) (U : Set (𝒳 × 𝒴)) :=
      hU_coe ▸ multiclassGraphShatters_imp_shattersSet_disagreementClass hf'
    exact hvc U hU_card hU_shat

/-- Inserting the empty set increases VC dimension by at most $1$. -/
theorem hasVCDimLe_insert_empty {𝒵 : Type u} {𝒞 : Set (Set 𝒵)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) : HasVCDimLe (insert ∅ 𝒞) (d + 1) := by
  classical
  intro U hUcard hUshat
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0⟩ := hUne
  let U' : Finset 𝒵 := U.erase u0
  have hU'card : U'.card = d + 1 := by
    rw [Finset.card_erase_of_mem hu0, hUcard]
    omega
  refine hvc U' hU'card fun T' hT' ↦ ?_
  by_cases hT'ne : (T' : Set 𝒵).Nonempty
  · obtain ⟨C, hCmem, hCeq⟩ :=
      hUshat (hT'.trans (Finset.coe_subset.mpr (Finset.erase_subset u0 U)))
    rcases hCmem with rfl | hC
    · simp only [inter_empty] at hCeq
      obtain ⟨t, ht⟩ := hT'ne
      rw [← hCeq] at ht
      exact False.elim (notMem_empty t ht)
    · refine ⟨C, hC, ?_⟩
      ext z
      constructor
      · intro hz
        have hzU : z ∈ (U : Set 𝒵) := Finset.erase_subset u0 U hz.1
        have hz_inter : z ∈ (U : Set 𝒵) ∩ C := ⟨hzU, hz.2⟩
        rw [hCeq] at hz_inter
        exact hz_inter
      · intro hz
        exact ⟨hT' hz, by
          have hz_inter : z ∈ T' := hz
          rw [← hCeq] at hz_inter
          exact hz_inter.2⟩
  · rw [not_nonempty_iff_eq_empty] at hT'ne
    subst hT'ne
    obtain ⟨C, hCmem, hCeq⟩ := hUshat (singleton_subset_iff.mpr (Finset.mem_coe.mpr hu0))
    rcases hCmem with rfl | hC
    · simp only [inter_empty] at hCeq
      exact False.elim (singleton_ne_empty u0 hCeq.symm)
    · refine ⟨C, hC, ?_⟩
      ext z
      simp only [mem_inter_iff, Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
      intro hzne hzC
      have hz_inter : z ∈ (U : Set 𝒵) ∩ C := ⟨Finset.erase_subset u0 U hzne, hzC⟩
      rw [hCeq, mem_singleton_iff] at hz_inter
      exact (Finset.ne_of_mem_erase hzne) hz_inter

private lemma truncLog_bound_for_eps {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧
      4 * ((d + 1 : ℝ) * truncLog (2 * Real.exp 1 * m / (d + 1)) / m) ≤ ε := by
  let d' : ℝ := d + 1
  have hd'_pos : 0 < d' := by positivity
  let c : ℝ := 2 * Real.exp 1 / d'
  have hc_pos : 0 < c := by positivity
  let K : ℝ := 4 * d' * max 2 (2 * √c / Real.log 2)
  have hK_pos : 0 < K := by positivity
  let m : ℕ := max 1 (Nat.ceil (K ^ 2 / ε ^ 2))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_ge : K ^ 2 / ε ^ 2 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (K ^ 2 / ε ^ 2))))
  have hsqrt_m : K / ε ≤ √(m : ℝ) := by
    have hle : (K / ε) ^ 2 ≤ (m : ℝ) := by
      rw [div_pow]
      exact hm_ge
    simpa [Real.sqrt_sq (div_pos hK_pos hε).le] using Real.sqrt_le_sqrt hle
  have hlog_cm : Real.logb 2 (c * m) ≤ 2 * √(c * m) / Real.log 2 := by
    rw [Real.logb]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    have hcm_pos : 0 < c * m := mul_pos hc_pos hm_pos
    have hsqrt_pos : 0 < √(c * m) := Real.sqrt_pos.mpr hcm_pos
    have hln : Real.log (√(c * m)) ≤ √(c * m) - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have hsq : Real.log (c * m) = 2 * Real.log (√(c * m)) := by
      conv_lhs => rw [← Real.sq_sqrt hcm_pos.le, Real.log_pow]
      norm_num
    linarith
  have htrunc_le : truncLog (c * m) ≤ max 2 (2 * √c / Real.log 2) * √(m : ℝ) := by
    rw [truncLog_def]
    refine max_le ?_ ?_
    · have h1m : (1 : ℝ) ≤ √(m : ℝ) := by
        simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast hm1)
      have h2le : (2 : ℝ) ≤ max 2 (2 * √c / Real.log 2) := le_max_left _ _
      nlinarith
    · refine hlog_cm.trans ?_
      rw [Real.sqrt_mul hc_pos.le]
      calc
        2 * (√c * √(m : ℝ)) / Real.log 2 = (2 * √c / Real.log 2) * √(m : ℝ) := by ring
        _ ≤ max 2 (2 * √c / Real.log 2) * √(m : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hdiv_sqrt : √(m : ℝ) / (m : ℝ) = 1 / √(m : ℝ) := by
    rw [div_eq_div_iff hm_pos.ne' (Real.sqrt_pos.mpr hm_pos).ne', one_mul,
      Real.mul_self_sqrt hm_pos.le]
  have harg : 2 * Real.exp 1 * m / (d + 1 : ℕ) = c * m := by
    push_cast
    simp only [c, d']
    ring
  refine ⟨m, hm1, ?_⟩
  calc
    4 * ((d + 1 : ℝ) * truncLog (2 * Real.exp 1 * m / (d + 1)) / m)
        = 4 * d' * (truncLog (c * m) / m) := by
          have harg' : 2 * Real.exp 1 * m / ((d : ℝ) + 1) = c * m := by simpa [d'] using harg
          rw [harg']
          ring
    _ ≤ 4 * d' * (max 2 (2 * √c / Real.log 2) * √(m : ℝ) / m) := by
      gcongr
    _ = K * (√(m : ℝ) / m) := by simp only [K]; ring
    _ = K / √(m : ℝ) := by rw [hdiv_sqrt, mul_one_div]
    _ ≤ ε := (div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp hsqrt_m)

private lemma truncLog_bound_for_delta {δ' : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ 4 * (truncLog (2 / δ') / m) ≤ ε := by
  let m : ℕ := max 1 (Nat.ceil (4 * truncLog (2 / δ') / ε))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_ge : 4 * truncLog (2 / δ') / ε ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  refine ⟨m, hm1, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ hm_pos, mul_comm (ε : ℝ)]
  exact (div_le_iff₀ hε).mp hm_ge

/-- Realizable PAC learnability under both absolute and squared losses for countable-domain
finite-range classes with finite $\gamma$-graph dimension below the minimum value gap. -/
theorem isRealizablePACLearnable_of_finite_range {𝒳 : Type u} [MeasurableSpace 𝒳]
    [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    (ℋ : Set (𝒳 → I)) (Y : Finset I) (hY : ∀ h ∈ ℋ, ∀ x : 𝒳, h x ∈ Y)
    (hdim : Y.card ≤ 1 ∨
      (2 ≤ Y.card ∧ ∃ γ : ℝ, 0 < γ ∧
        (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → γ < |(u : ℝ) - v|) ∧
        gammaGraphDim ℋ γ < ⊤)) :
    IsRealizablePACLearnable ℋ .abs ∧ IsRealizablePACLearnable ℋ .sq := by
  classical
  have hAllMeas : ∀ f : 𝒳 → I, Measurable f := fun f ↦ measurable_of_countable f
  have hVacuous : realizableDistributions ℋ = ∅ →
      IsRealizablePACLearnable ℋ .abs ∧ IsRealizablePACLearnable ℋ .sq := by
    intro hD_empty
    constructor <;> intro ε _ δ _ <;>
      exact ⟨0, fun _ _ ↦ 0, fun _ ↦ hAllMeas _, fun D hD ↦ by
        rw [hD_empty] at hD; exact False.elim hD⟩
  by_cases hℋ_empty : ℋ = ∅
  · refine hVacuous ?_
    ext D
    simp [mem_realizableDistributions_iff, hℋ_empty]
  obtain ⟨h0, hh0⟩ := Set.nonempty_iff_ne_empty.mpr hℋ_empty
  by_cases hY_empty : Y = ∅
  · refine hVacuous ?_
    ext D
    simp only [mem_realizableDistributions_iff, mem_empty_iff_false, iff_false, not_and]
    intro hP ⟨h, hh, _⟩
    have hempty : IsEmpty 𝒳 := ⟨fun x ↦ by have := hY h hh x; simp [hY_empty] at this⟩
    have hD_univ : D Set.univ = 0 := by
      have : (Set.univ : Set (𝒳 × I)) = ∅ := Set.eq_empty_of_isEmpty _
      rw [this, measure_empty]
    have h1 := hP.measure_univ
    rw [hD_univ] at h1
    exact zero_ne_one h1
  rcases hdim with hY1 | ⟨_, γ, hγ_pos, hγ_gap, hγ_fin⟩
  · have hY_card : Y.card = 1 := by
      have hpos : 0 < Y.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hY_empty)
      omega
    obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp hY_card
    have hconst : ∀ h ∈ ℋ, ∀ x : 𝒳, h x = y0 := fun h hh x ↦ by
      have := hY h hh x
      rwa [hy0_eq, Finset.mem_singleton] at this
    have hlearn : ∀ ℓ : RegressionLoss, IsRealizablePACLearnable ℋ ℓ := by
      intro ℓ ε hε δ hδ
      refine ⟨0, fun _ _ ↦ y0, fun _ ↦ hAllMeas _, fun D hD ↦ ?_⟩
      obtain ⟨hP, hstar, hhstar, herr⟩ := hD
      have hEq : (fun _ : 𝒳 ↦ y0) = hstar := funext fun x ↦ (hconst hstar hhstar x).symm
      have hrisk0 : regressionRisk D ℓ (fun _ : 𝒳 ↦ y0) = 0 := by
        rw [hEq]
        cases ℓ with
        | abs => exact absRisk_eq_zero_of_regressionDisagreement_eq_zero D herr
        | sq => exact sqRisk_eq_zero_of_regressionDisagreement_eq_zero D herr
      have hset : {S : Fin 0 → 𝒳 × I | ε < regressionRisk D ℓ (fun _ ↦ y0)} = ∅ := by
        ext S
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        linarith [hε.1, hrisk0]
      rw [hset, measureReal_empty]
      exact hδ.1.le
    exact ⟨hlearn .abs, hlearn .sq⟩
  · let d : ℕ := (gammaGraphDim ℋ γ).toNat
    have hd_coe : (d : ℕ∞) = gammaGraphDim ℋ γ := ENat.natCast_toNat hγ_fin.ne
    have hG0_le : gammaGraphDim ℋ 0 ≤ (d : ℕ∞) := by
      rw [gammaGraphDim_le_iff]
      intro W hW0
      have hWγ : GammaGraphShatters ℋ γ (W : Set 𝒳) := by
        by_cases hWe : (W : Set 𝒳) = ∅
        · refine ⟨h0, fun B hBW ↦ ⟨h0, hh0, fun _ _ ↦ rfl, fun x hx ↦
            False.elim (by rw [hWe] at hBW; exact hBW hx)⟩⟩
        · obtain ⟨f, hf⟩ := hW0
          obtain ⟨h_emp, hh_emp, h_emp_eq, _⟩ := hf ∅ (empty_subset _)
          refine ⟨f, fun B hBW ↦ ?_⟩
          obtain ⟨hB, hhB, hB1, hB2⟩ := hf B hBW
          refine ⟨hB, hhB, hB1, fun x hxB ↦ ?_⟩
          have hxW : x ∈ (W : Set 𝒳) := hBW hxB
          have hfx : f x = h_emp x := (h_emp_eq x ⟨hxW, notMem_empty x⟩).symm
          have hne : hB x ≠ f x := fun hEq ↦ by
            have := hB2 x hxB
            simp [hEq] at this
          rw [hfx] at hne ⊢
          exact hγ_gap (hB x) (hY hB hhB x) (h_emp x) (hY h_emp hh_emp x) hne
      exact Nat.cast_le.mp (hd_coe ▸ le_gammaGraphDim_of_shatters hWγ)
    have hvc_err : HasVCDimLe (disagreementClass ℋ) d := by
      rw [← multiclassGraphDim_le_iff_hasVCDimLe_disagreementClass, ← gammaGraphDim_zero]
      exact hG0_le
    have hvc_D : HasVCDimLe (insert ∅ (disagreementClass ℋ)) (d + 1) :=
      hasVCDimLe_insert_empty hvc_err
    have hlearn : ∀ ℓ : RegressionLoss, IsRealizablePACLearnable ℋ ℓ := by
      intro ℓ ε hε δ hδ
      let δ' : ℝ := min δ (1 / 2)
      have hδ'_pos : 0 < δ' := lt_min hδ.1 (by norm_num)
      have hδ'_half : δ' ≤ 1 / 2 := min_le_right _ _
      have hδ'_le : δ' ≤ δ := min_le_left _ _
      obtain ⟨m1, hm1, hm1_bd⟩ := truncLog_bound_for_eps (d := d) hε.1
      obtain ⟨m2, hm2, hm2_bd⟩ := truncLog_bound_for_delta (δ' := δ') hε.1
      let m : ℕ := max m1 m2
      have hm_pos_nat : 1 ≤ m := hm1.trans (le_max_left m1 m2)
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos_nat
      have hm1_le : (m1 : ℝ) ≤ m := by exact_mod_cast le_max_left m1 m2
      have hm2_le : (m2 : ℝ) ≤ m := by exact_mod_cast le_max_right m1 m2
      let d' : ℝ := d + 1
      have hd'_pos : 0 < d' := by positivity
      have hterm1 : 4 * (d' * truncLog (2 * Real.exp 1 * m / d') / m) ≤ ε := by
        have hanti := truncLog_mul_div_le_of_le (c := 2 * Real.exp 1 / d') (by positivity)
          (by exact_mod_cast hm1) hm1_le
        have hanti' : truncLog (2 * Real.exp 1 * m / d') / m ≤
            truncLog (2 * Real.exp 1 * m1 / d') / m1 := by
          simpa [div_mul_eq_mul_div] using hanti
        calc
          4 * (d' * truncLog (2 * Real.exp 1 * m / d') / m)
              = 4 * (d' * (truncLog (2 * Real.exp 1 * m / d') / m)) := by ring
          _ ≤ 4 * (d' * (truncLog (2 * Real.exp 1 * m1 / d') / m1)) := by gcongr
          _ = 4 * ((d + 1 : ℝ) * truncLog (2 * Real.exp 1 * m1 / (d + 1)) / m1) := by
            simp [d']; ring
          _ ≤ ε := hm1_bd
      have hterm2 : 4 * (truncLog (2 / δ') / m) ≤ ε := by
        calc
          4 * (truncLog (2 / δ') / m) ≤ 4 * (truncLog (2 / δ') / m2) := by
            gcongr
            exact (truncLog_pos _).le
          _ ≤ ε := hm2_bd
      let η : ℝ := 4 * max ((d + 1 : ℕ) * truncLog (2 * Real.exp 1 * m / (d + 1 : ℕ)) / m)
        (truncLog (2 / δ') / m)
      have hη_le : η ≤ ε := by
        dsimp only [η]
        rw [Nat.cast_add, Nat.cast_one]
        change 4 * max (d' * truncLog (2 * Real.exp 1 * m / d') / m)
          (truncLog (2 / δ') / m) ≤ ε
        rw [mul_max_of_nonneg _ _ (by norm_num)]
        exact max_le hterm1 hterm2
      have hη_pos : 0 < η := by
        have h2 : 0 < truncLog (2 / δ') / m := div_pos (truncLog_pos _) hm_pos
        exact mul_pos (by norm_num) (lt_max_of_lt_right h2)
      let τ : 𝒳 × I → 𝒳 × Option Y :=
        fun p ↦ (p.fst, if hy : p.snd ∈ Y then some ⟨p.snd, hy⟩ else none)
      let τm : (Fin m → 𝒳 × I) → (Fin m → 𝒳 × Option Y) := fun S i ↦ τ (S i)
      let Cons : Set (Fin m → 𝒳 × Option Y) :=
        {c | ∃ h ∈ ℋ, ∀ i, (c i).snd.map Subtype.val = some (h (c i).fst)}
      let hc : (Fin m → 𝒳 × Option Y) → (𝒳 → I) := fun c ↦
        if hc_mem : c ∈ Cons then hc_mem.choose else h0
      have hc_mem_ℋ : ∀ c, hc c ∈ ℋ := fun c ↦ by
        dsimp only [hc]
        split_ifs with hmem
        · exact hmem.choose_spec.1
        · exact hh0
      have hc_fit : ∀ {c : Fin m → 𝒳 × Option Y} (hmem : c ∈ Cons) (i : Fin m),
          some (hc c (c i).fst) = (c i).snd.map Subtype.val := fun {c} hmem i ↦ by
        have hce : hc c = hmem.choose := by
          dsimp only [hc]
          split_ifs
          rfl
        rw [hce]
        exact (hmem.choose_spec.2 i).symm
      let A : (Fin m → 𝒳 × I) → (𝒳 → I) := fun S ↦ hc (τm S)
      let G : (Fin m → 𝒳 × I) → Set (𝒳 × I) := fun S ↦
        if τm S ∈ Cons then disagreementSet (A S) else ∅
      have hG_mem : ∀ S, G S ∈ insert ∅ (disagreementClass ℋ) := fun S ↦ by
        dsimp only [G]
        split_ifs
        · exact Or.inr ⟨A S, hc_mem_ℋ _, rfl⟩
        · exact Or.inl rfl
      have hG_disj : ∀ S i, S i ∉ G S := fun S i ↦ by
        by_cases hmem : τm S ∈ Cons
        · have hG_eq : G S = disagreementSet (A S) := by
            dsimp only [G]
            split_ifs
            rfl
          rw [hG_eq, mem_disagreementSet_iff, not_not]
          change hc (τm S) (S i).fst = (S i).snd
          have hfit := hc_fit hmem i
          dsimp only [τm, τ] at hfit
          split_ifs at hfit with hy
          · exact Option.some.inj hfit
          · simp at hfit
        · have hG_eq : G S = ∅ := by
            dsimp only [G]
            split_ifs
            rfl
          rw [hG_eq]
          exact notMem_empty _
      have hfiber_meas : ∀ c : Fin m → 𝒳 × Option Y,
          MeasurableSet (τm ⁻¹' {c}) := fun c ↦ by
        have hpre : τm ⁻¹' {c} =
            ⋂ i : Fin m, (fun S : Fin m → 𝒳 × I ↦ S i) ⁻¹' (τ ⁻¹' {c i}) := by
          ext S
          simp [τm, funext_iff]
        rw [hpre]
        refine MeasurableSet.iInter fun i ↦ ?_
        rcases hci : c i with ⟨a, b⟩
        cases b with
        | none =>
          have hsub : τ ⁻¹' {(a, none)} = {a} ×ˢ (Y : Set I)ᶜ := by
            ext p
            simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, τ, mem_prod, mem_compl_iff,
              Finset.mem_coe]
            constructor
            · rintro ⟨rfl, hb⟩
              refine ⟨rfl, fun hpY ↦ ?_⟩
              simp [hpY] at hb
            · rintro ⟨rfl, hpY⟩
              simp [hpY]
          have hτ_meas : MeasurableSet (τ ⁻¹' {(a, none)}) := by
            rw [hsub]
            exact (MeasurableSet.singleton a).prod Y.measurableSet.compl
          exact hτ_meas.preimage (measurable_pi_apply i)
        | some y =>
          have hsub : τ ⁻¹' {(a, some y)} = {a} ×ˢ {y.1} := by
            ext p
            simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, τ, mem_prod]
            constructor
            · rintro ⟨rfl, hb⟩
              refine ⟨rfl, ?_⟩
              split_ifs at hb with hpY
              · exact congrArg Subtype.val (Option.some.inj hb)
            · rintro ⟨rfl, hpy⟩
              refine ⟨rfl, ?_⟩
              have hy : p.snd ∈ Y := hpy ▸ y.2
              split_ifs
              exact congrArg some (Subtype.ext hpy)
          have hτ_meas : MeasurableSet (τ ⁻¹' {(a, some y)}) := by
            rw [hsub]
            exact (MeasurableSet.singleton a).prod (MeasurableSet.singleton y.1)
          exact hτ_meas.preimage (measurable_pi_apply i)
      have hG_graph_eq : {p : (Fin m → 𝒳 × I) × (𝒳 × I) | p.snd ∈ G p.fst} =
          ⋃ c ∈ Cons, (τm ⁻¹' {c}) ×ˢ disagreementSet (hc c) := by
        ext ⟨S, q⟩
        simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff, G, A]
        constructor
        · intro hq
          split_ifs at hq with hmem
          · exact ⟨τm S, hmem, rfl, hq⟩
          · exact False.elim hq
        · rintro ⟨c, hmem, rfl, hq⟩
          split_ifs
          exact hq
      have hG_meas : MeasurableSet {p : (Fin m → 𝒳 × I) × (𝒳 × I) | p.snd ∈ G p.fst} := by
        rw [hG_graph_eq]
        refine MeasurableSet.biUnion Cons.to_countable fun c _ ↦ ?_
        exact (hfiber_meas c).prod (measurableSet_disagreement_unitInterval (hAllMeas (hc c)))
      refine ⟨m, A, fun _ ↦ hAllMeas _, fun D hD ↦ ?_⟩
      obtain ⟨hP, hstar, hhstar, herr⟩ := hD
      let 𝒢m : Set (Fin m → 𝒳 × I) := {S | ∀ i : Fin m, S i ∉ disagreementSet hstar}
      have hdis_star_meas : MeasurableSet (disagreementSet hstar) :=
        measurableSet_disagreement_unitInterval (hAllMeas hstar)
      have hGm_meas : MeasurableSet 𝒢m := by
        have : 𝒢m =
            ⋂ i : Fin m, (fun S : Fin m → 𝒳 × I ↦ S i) ⁻¹' (disagreementSet hstar)ᶜ := by
          ext S
          simp [𝒢m]
        rw [this]
        exact MeasurableSet.iInter fun i ↦ hdis_star_meas.compl.preimage (measurable_pi_apply i)
      have hdis_null : D (disagreementSet hstar) = 0 := by
        rwa [regressionDisagreement_def, Measure.real,
          ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top D _)] at herr
      have hGm_full : (Measure.pi fun _ : Fin m ↦ D) 𝒢m = 1 := by
        have hbox : 𝒢m = Set.univ.pi fun _ : Fin m ↦ (disagreementSet hstar)ᶜ := by
          ext S
          simp [𝒢m]
        rw [hbox, Measure.pi_pi]
        have hcomp : D (disagreementSet hstar)ᶜ = 1 := by
          rw [measure_compl hdis_star_meas (measure_ne_top D _), hdis_null, measure_univ, tsub_zero]
        simp [hcomp]
      have hGmc_zero : (Measure.pi fun _ : Fin m ↦ D).real 𝒢mᶜ = 0 := by
        rw [measureReal_def, measure_compl hGm_meas (measure_ne_top _ _), hGm_full,
          measure_univ, tsub_self, ENNReal.toReal_zero]
      have hbad_sub : {S : Fin m → 𝒳 × I | ε < regressionRisk D ℓ (A S)} ⊆
          𝒢mᶜ ∪ {S : Fin m → 𝒳 × I | η < D.real (G S)} := by
        intro S hS
        by_cases hSG : S ∈ 𝒢m
        · refine Or.inr ?_
          have hS_cons : τm S ∈ Cons := by
            refine ⟨hstar, hhstar, fun i ↦ ?_⟩
            have hi : hstar (S i).fst = (S i).snd := by
              have := hSG i
              simpa [mem_disagreementSet_iff, not_not] using this
            have hy : (S i).snd ∈ Y := hi ▸ hY hstar hhstar (S i).fst
            dsimp only [τm, τ]
            split_ifs
            simp [hi]
          have hG_eq : G S = disagreementSet (A S) := by
            dsimp only [G]
            split_ifs
            rfl
          have hrisk_le : regressionRisk D ℓ (A S) ≤ D.real (G S) := by
            have hdis_meas : MeasurableSet (disagreementSet (A S)) :=
              measurableSet_disagreement_unitInterval (hAllMeas (A S))
            have habs_le : absRisk D (A S) ≤ D.real (disagreementSet (A S)) := by
              rw [absRisk_def, ← integral_indicator_one hdis_meas]
              refine integral_mono (integrable_abs_sub_unitInterval D (hAllMeas (A S)))
                ((integrable_const (1 : ℝ)).indicator hdis_meas) fun p ↦ ?_
              by_cases hp : p ∈ disagreementSet (A S)
              · simp [Set.indicator_of_mem hp, abs_sub_le_one_unitInterval]
              · have hp_eq : A S p.fst = p.snd := by
                  simpa [mem_disagreementSet_iff, not_not] using hp
                simp [hp, hp_eq]
            rw [hG_eq]
            cases ℓ with
            | abs => exact habs_le
            | sq => exact (sqRisk_le_absRisk D (hAllMeas (A S))).trans habs_le
          exact lt_of_le_of_lt hη_le (lt_of_lt_of_le hS hrisk_le)
        · exact Or.inl hSG
      have hblumer := hvc_D.measureReal_consistentSet_error_gt_truncLog D hm_pos_nat hG_mem hG_disj
        hG_meas hδ'_pos hδ'_half
      have hbad_le : (Measure.pi fun _ : Fin m ↦ D).real
          {S : Fin m → 𝒳 × I | ε < regressionRisk D ℓ (A S)} ≤
          (Measure.pi fun _ : Fin m ↦ D).real 𝒢mᶜ +
          (Measure.pi fun _ : Fin m ↦ D).real {S : Fin m → 𝒳 × I | η < D.real (G S)} :=
        (measureReal_mono hbad_sub).trans (measureReal_union_le _ _)
      have hη_le_delta : (Measure.pi fun _ : Fin m ↦ D).real
          {S : Fin m → 𝒳 × I | η < D.real (G S)} ≤ δ' := by
        simpa [η] using hblumer
      linarith
    exact ⟨hlearn .abs, hlearn .sq⟩

end FiniteRange

end PaperLib.Statistics
