/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Couplings, Poisson Approximation, Block Decorrelation, and Borel–Cantelli Density

Reusable probability and coupling inequalities proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for dynamical Poisson approximations:
Bernoulli–Poisson total-variation and Poisson rate-perturbation bounds, functional Chen–Stein
Poisson approximation for disjoint block sums of i.i.d. Bernoulli variables, the Su–Bunimovich
stationary block-decorrelation inequality, telescoping subset and marginal perturbations, and
Borel–Cantelli / Schur–Borel–Cantelli density lemmas.

## Main results

- `PaperLib.ProbabilityTheory.abs_integral_pi_sub_pi_le`: product-measure telescoping bound on
  `(i : Fin n) → α i` for `[0, 1]`-valued measurable observables.
- `PaperLib.ProbabilityTheory.bernoulli_poisson_tv_le`,
  `PaperLib.ProbabilityTheory.poissonMeasure_rate_perturbation_le`,
  `PaperLib.ProbabilityTheory.hasLaw_bernoulliMeasure_of_zero_or_one`: single-variable
  Bernoulli–Poisson total-variation bound, Poisson rate-perturbation estimate, and Bernoulli law
  criterion for a.e. `{0, 1}`-valued variables.
- `PaperLib.ProbabilityTheory.iid_bernoulli_poisson_functional_tv_le`,
  `PaperLib.ProbabilityTheory.iid_bernoulli_poisson_functional_tv_le_of_rates`: functional
  Arratia–Goldstein–Gordon / Chen–Stein Poisson approximation for disjoint block sums of i.i.d.
  Bernoulli trials.
- `PaperLib.ProbabilityTheory.abs_integral_stationary_sub_iid_le`,
  `PaperLib.ProbabilityTheory.abs_integral_comp_sub_le_of_subset`,
  `PaperLib.ProbabilityTheory.abs_integral_iid_sub_le_of_marginals`: Su–Bunimovich stationary
  block decorrelation inequality and subset/marginal perturbation bounds.
- `PaperLib.ProbabilityTheory.ae_eventually_le_of_weak_type_summable`,
  `PaperLib.ProbabilityTheory.ae_eventually_inter_le_of_schur_integral`,
  `PaperLib.ProbabilityTheory.ae_exists_pos_forall_le_of_schur_integral`: Borel–Cantelli density
  and Schur–Borel–Cantelli intersection lemmas.

## References

- R. Arratia, L. Goldstein, and L. Gordon, *Two moments suffice for Poisson approximations: the
  Chen-Stein method*, Ann. Probab. **17** (1989), no. 1, 9–25.
- A. D. Barbour, L. Holst, and S. Janson, *Poisson Approximation*, Oxford Studies in Probability
  **2**, Clarendon Press, Oxford, 1992.
- L. H. Y. Chen, *Poisson approximation for dependent trials*, Ann. Probab. **3** (1975), no. 3,
  534–545.
- [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021], 3rd ed., Probability
  Theory and Stochastic Modelling **99**, Springer Nature Switzerland, 2021, ISBN
  978-3-030-61870-4, doi:10.1007/978-3-030-61871-1.

## Tags

coupling, total variation, Chen-Stein, Poisson approximation, block decorrelation, Borel-Cantelli
-/

public section

open MeasureTheory Filter Set
open _root_.ProbabilityTheory
open scoped BigOperators ENNReal NNReal unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### Helper integrability and interval utilities -/

private lemma integrable_of_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2)

private lemma mul_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

private lemma ind01_mem_Icc (x : ℕ) (hx : x = 0 ∨ x = 1) : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma indicator_natCast_mem_Icc {Ω : Type*} (E : Set Ω) (ω : Ω) :
    ((Set.indicator E (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ω ∈ E <;> simp [h]

private lemma abs_integral_sub_le_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {c : ℝ} (hfg : ∀ x, |f x - g x| ≤ c) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ c := by
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (integrable_const c) (ae_of_all _ hfg)).trans_eq (by simp))

/-! ### 1. Product-measure telescoping and Bernoulli–Poisson total-variation bounds -/

/-- Product-measure telescoping bound on `(i : Fin n) → α i` for `[0, 1]`-valued measurable
observables. -/
theorem abs_integral_pi_sub_pi_le {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    {μ ν : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {δ : Fin n → ℝ}
    (hstep : ∀ i : Fin n, ∀ g : α i → ℝ, Measurable g → (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) →
      |∫ x, g x ∂(μ i) - ∫ x, g x ∂(ν i)| ≤ δ i)
    {G : (∀ i, α i) → ℝ} (hG_meas : Measurable G)
    (hG_bdd : ∀ y, G y ∈ Set.Icc (0 : ℝ) 1) :
    |∫ y, G y ∂(Measure.pi μ) - ∫ y, G y ∂(Measure.pi ν)| ≤ ∑ i : Fin n, δ i := by
  induction n with
  | zero =>
    simp_rw [show ∀ y : (i : Fin 0) → α i, y = fun i ↦ i.elim0 from
      fun y ↦ funext fun i ↦ i.elim0]
    simp [integral_const, probReal_univ]
  | succ n ih =>
    -- Step 1: Split off coordinate `0` via `piFinSuccAbove` and introduce the hybrid integral.
    let e := MeasurableEquiv.piFinSuccAbove α 0
    let α' : Fin n → Type _ := fun i ↦ α ((0 : Fin (n + 1)).succAbove i)
    let μ' : ∀ i, Measure (α' i) := fun i ↦ μ ((0 : Fin (n + 1)).succAbove i)
    let ν' : ∀ i, Measure (α' i) := fun i ↦ ν ((0 : Fin (n + 1)).succAbove i)
    have (i : Fin n) : IsProbabilityMeasure (μ' i) := inferInstanceAs (IsProbabilityMeasure (μ _))
    have (i : Fin n) : IsProbabilityMeasure (ν' i) := inferInstanceAs (IsProbabilityMeasure (ν _))
    have hi {m0 : Measure (α 0)} {mt : Measure (∀ i, α' i)} [IsProbabilityMeasure m0]
        [IsProbabilityMeasure mt] :
        Integrable (fun p : α 0 × (∀ i, α' i) ↦ G (e.symm p)) (m0.prod mt) :=
      integrable_of_mem_Icc (hG_meas.comp e.symm.measurable).aestronglyMeasurable fun _ ↦ hG_bdd _
    let Imid := ∫ p, G (e.symm p) ∂((ν 0).prod (Measure.pi μ'))
    rw [show ∫ y, G y ∂(Measure.pi μ) =
          ∫ y', ∫ x, G (e.symm (x, y')) ∂(μ 0) ∂(Measure.pi μ') from by
        rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
        exact integral_prod_symm _ hi,
      show ∫ y, G y ∂(Measure.pi ν) =
          ∫ x, ∫ y', G (e.symm (x, y')) ∂(Measure.pi ν') ∂(ν 0) from by
        rw [← ((measurePreserving_piFinSuccAbove ν 0).symm).integral_comp']
        exact integral_prod _ hi, Fin.sum_univ_succ]
    -- Step 2: Bound the first-coordinate swap and apply the induction hypothesis on the tail.
    refine (abs_sub_le _ Imid _).trans (add_le_add ?_ ?_)
    · rw [show Imid = ∫ y', ∫ x, G (e.symm (x, y')) ∂(ν 0) ∂(Measure.pi μ') from
          integral_prod_symm _ (hi (m0 := ν 0) (mt := Measure.pi μ'))]
      exact abs_integral_sub_le_const
        (hi (m0 := μ 0) (mt := Measure.pi μ')).integral_prod_right
        (hi (m0 := ν 0) (mt := Measure.pi μ')).integral_prod_right
        fun y' ↦ hstep 0 (fun x ↦ G (e.symm (x, y')))
          (hG_meas.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))
          fun _ ↦ hG_bdd _
    · rw [show Imid = ∫ x, ∫ y', G (e.symm (x, y')) ∂(Measure.pi μ') ∂(ν 0) from
          integral_prod _ (hi (m0 := ν 0) (mt := Measure.pi μ'))]
      exact abs_integral_sub_le_const
        (hi (m0 := ν 0) (mt := Measure.pi μ')).integral_prod_left
        (hi (m0 := ν 0) (mt := Measure.pi ν')).integral_prod_left
        fun x ↦ (ih (α := α') (μ := μ') (ν := ν')
          (δ := fun i ↦ δ ((0 : Fin (n + 1)).succAbove i))
          (fun i g hg_meas hg_bdd ↦ hstep ((0 : Fin (n + 1)).succAbove i) g hg_meas hg_bdd)
          (hG_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
          fun _ ↦ hG_bdd _).trans_eq (by simp only [Fin.succAbove_zero])

/-- Single-variable Bernoulli–Poisson TV bound for `[0, 1]`-valued `h : ℕ → ℝ`. -/
theorem bernoulli_poisson_tv_le (p : ℝ≥0) {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Set.Icc (0 : ℝ) 1) :
    |((1 - (p : ℝ)) * h 0 + (p : ℝ) * h 1) - ∫ k, h k ∂(poissonMeasure p)| ≤ (p : ℝ) ^ 2 := by
  -- Step 1: Decompose total mass and expectation into `k = 0`, `k = 1`, and `k ≥ 2`.
  let w : ℕ → ℝ := fun k ↦ Real.exp (-(p : ℝ)) * (p : ℝ) ^ k / (Nat.factorial k : ℝ)
  have hsw : Summable w := (hasSum_one_poissonMeasure p).summable
  have hswh : Summable (fun k ↦ w k * h k) :=
    hsw.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hh k).1)
      (fun k ↦ mul_le_of_le_one_right (by positivity) (hh k).2)
  have hw_split : 1 = w 0 + w 1 + ∑' k, w (k + 2) := by
    have h0 := hsw.tsum_eq_zero_add
    have h1 := ((summable_nat_add_iff 1).mpr hsw).tsum_eq_zero_add
    rw [(hasSum_one_poissonMeasure p).tsum_eq] at h0
    simp only [zero_add, add_assoc] at h0 h1
    linarith
  have hwh_split : ∫ k, h k ∂(poissonMeasure p) =
      w 0 * h 0 + w 1 * h 1 + ∑' k, w (k + 2) * h (k + 2) := by
    rw [integral_poissonMeasure]
    simp only [smul_eq_mul]
    have h0 := hswh.tsum_eq_zero_add
    have h1 := ((summable_nat_add_iff 1).mpr hswh).tsum_eq_zero_add
    simp only [zero_add, add_assoc] at h0 h1
    change ∑' k, w k * h k = _
    linarith
  -- Step 2: Bound the positive mass at `k = 1` and negative masses at `k = 0` and `k ≥ 2`.
  have ht0 : 0 ≤ ∑' k, w (k + 2) * h (k + 2) :=
    tsum_nonneg fun k ↦ mul_nonneg (by positivity) (hh _).1
  have ht1 : ∑' k, w (k + 2) * h (k + 2) ≤ ∑' k, w (k + 2) :=
    ((summable_nat_add_iff 2).mpr hswh).tsum_le_tsum
      (fun k ↦ mul_le_of_le_one_right (by positivity) (hh _).2) ((summable_nat_add_iff 2).mpr hsw)
  have hw0 : w 0 = Real.exp (-(p : ℝ)) := by simp [w]
  have hw1 : w 1 = Real.exp (-(p : ℝ)) * (p : ℝ) := by simp [w]
  have hneg : (1 - (p : ℝ)) - w 0 ≤ 0 := by linarith [Real.one_sub_le_exp_neg (p : ℝ), hw0]
  have hpos : 0 ≤ (p : ℝ) - w 1 := by
    rw [hw1]
    nlinarith [p.coe_nonneg, Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.coe_nonneg)]
  have hpmul : (p : ℝ) * (1 - Real.exp (-(p : ℝ))) ≤ (p : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (by linarith [Real.one_sub_le_exp_neg (p : ℝ)]) p.coe_nonneg).trans_eq (sq (p : ℝ)).symm
  rw [show ((1 - (p : ℝ)) * h 0 + (p : ℝ) * h 1) - ∫ k, h k ∂(poissonMeasure p) =
      ((1 - (p : ℝ)) - w 0) * h 0 + ((p : ℝ) - w 1) * h 1 - ∑' k, w (k + 2) * h (k + 2) from by
    rw [hwh_split]
    ring, abs_le]
  refine ⟨?_, ?_⟩
  · have := show (1 - (p : ℝ)) - w 0 ≤ ((1 - (p : ℝ)) - w 0) * h 0 by nlinarith [(hh 0).1, (hh 0).2]
    have := mul_nonneg hpos (hh 1).1
    linarith [hw0, hw1, hw_split]
  · have := mul_nonpos_of_nonpos_of_nonneg hneg (hh 0).1
    have := show ((p : ℝ) - w 1) * h 1 ≤ (p : ℝ) - w 1 by nlinarith [(hh 1).1, (hh 1).2]
    linarith [show (p : ℝ) - w 1 = (p : ℝ) * (1 - Real.exp (-(p : ℝ))) by rw [hw1]; ring]

private lemma poissonMeasure_rate_perturbation_le_of_le {r₁ r₂ : ℝ≥0} (hr : r₁ ≤ r₂)
    {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Set.Icc (0 : ℝ) 1) :
    |∫ k, h k ∂(poissonMeasure r₂) - ∫ k, h k ∂(poissonMeasure r₁)| ≤ (r₂ : ℝ) - (r₁ : ℝ) := by
  let d : ℝ≥0 := r₂ - r₁
  let P : Measure (ℕ × ℕ) := (poissonMeasure r₁).prod (poissonMeasure d)
  let ind : ℕ × ℕ → ℝ := fun z ↦ if z.2 = 0 then 0 else 1
  have hint (f : ℕ × ℕ → ℝ) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) : Integrable f P :=
    integrable_of_mem_Icc Measurable.of_discrete.aestronglyMeasurable hf
  have hind : Integrable ind P := hint ind fun z ↦ by dsimp [ind]; split_ifs <;> norm_num
  have hI : ∫ z : ℕ × ℕ, ind z ∂P = 1 - Real.exp (-(d : ℝ)) := by
    rw [integral_prod _ hind]
    simp only [ind]
    rw [integral_const (∫ n : ℕ, (if n = 0 then (0 : ℝ) else 1) ∂poissonMeasure d),
      probReal_univ, one_smul,
      show (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else 1) =
          fun n ↦ (1 : ℝ) - Set.indicator ({0} : Set ℕ) (fun _ ↦ (1 : ℝ)) n from funext fun n ↦ by
        by_cases hn : n = 0 <;> simp [hn],
      integral_sub (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator .of_discrete),
      integral_const, probReal_univ, one_smul, integral_indicator .of_discrete,
      setIntegral_const, smul_eq_mul, mul_one, poissonMeasure_real_singleton]
    simp
  rw [show ∫ k, h k ∂(poissonMeasure r₂) = ∫ z : ℕ × ℕ, h (z.1 + z.2) ∂P from by
      rw [show r₂ = r₁ + d from (add_tsub_cancel_of_le hr).symm,
        ← poissonMeasure_conv_poissonMeasure, Measure.conv,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable],
    show ∫ k, h k ∂(poissonMeasure r₁) = ∫ z : ℕ × ℕ, h z.1 ∂P from by
      simpa only [integral_const, probReal_univ, one_smul] using
        (integral_prod_symm (fun z : ℕ × ℕ ↦ h z.1) (hint _ fun _ ↦ hh _)).symm,
    ← integral_sub (hint _ fun _ ↦ hh _) (hint _ fun _ ↦ hh _)]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
    abs_nonneg _) hind (ae_of_all _ fun z ↦ by
      dsimp [ind]
      split_ifs with hz
      · simp [hz]
      · rw [abs_le]
        constructor <;>
          linarith [(hh (z.1 + z.2)).1, (hh (z.1 + z.2)).2, (hh z.1).1, (hh z.1).2])).trans ?_)
  rw [hI]
  linarith [Real.one_sub_le_exp_neg (d : ℝ), NNReal.coe_sub hr]

/-- Poisson rate perturbation TV bound: discrepancy at most `|(r₁ : ℝ) - (r₂ : ℝ)|`. -/
theorem poissonMeasure_rate_perturbation_le (r₁ r₂ : ℝ≥0) {h : ℕ → ℝ}
    (hh : ∀ k, h k ∈ Set.Icc (0 : ℝ) 1) :
    |∫ k, h k ∂(poissonMeasure r₁) - ∫ k, h k ∂(poissonMeasure r₂)| ≤ |(r₁ : ℝ) - (r₂ : ℝ)| := by
  wlog hr : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [abs_sub_comm (∫ k, h k ∂(poissonMeasure r₁)), abs_sub_comm (r₁ : ℝ)]
    exact this r₂ r₁ (le_of_not_ge hr)
  rw [abs_sub_comm (∫ k, h k ∂(poissonMeasure r₁)), abs_sub_comm (r₁ : ℝ),
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr))]
  exact poissonMeasure_rate_perturbation_le_of_le hr hh

/-- Any a.e. `{0, 1}`-valued random variable with `P.real {ω | X ω = 1} = p` has law
`bernoulliMeasure 1 0 p`. -/
theorem hasLaw_bernoulliMeasure_of_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX_meas : AEMeasurable X P)
    (hX_val : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) {p : I}
    (hX_prob : P.real {ω | X ω = 1} = (p : ℝ)) :
    HasLaw X (bernoulliMeasure (1 : ℕ) 0 p) P := by
  have hs : NullMeasurableSet {ω | X ω = 1} P := hX_meas.nullMeasurable (.singleton 1)
  have hae : X =ᵐ[P] ({ω | X ω = 1} : Set Ω).indicator (1 : Ω → ℕ) :=
    hX_val.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have hp_eq : (⟨P.real {ω | X ω = 1}, by simp⟩ : I) = p := Subtype.ext hX_prob
  exact hp_eq ▸ (hasLaw_indicator_one_bernoulliMeasure (M := ℕ) hs).congr hae

private lemma map_sum_disjoint_pi_poissonMeasure {n m : ℕ} (p : ℝ≥0)
    (S : Fin m → Finset (Fin n)) (hS : Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂))) :
    (Measure.pi fun _ : Fin n ↦ poissonMeasure p).map
        (fun (x : Fin n → ℕ) (j : Fin m) ↦ ∑ i ∈ S j, x i) =
      Measure.pi fun j : Fin m ↦ poissonMeasure ((S j).card * p) := by
  classical
  let f : Fin n → Option (Fin m) := fun i ↦
    if h : ∃ j : Fin m, i ∈ S j then some (Classical.choose h) else none
  have hf_eq (j : Fin m) : Finset.univ.filter (fun i ↦ f i = some j) = S j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · split_ifs at hi with hex
      exact (Option.some.inj hi) ▸ Classical.choose_spec hex
    · have hex : ∃ j', i ∈ S j' := ⟨j, hi⟩
      simp only [hex, ↓reduceDIte, Option.some.injEq]
      by_contra hne
      exact Finset.disjoint_left.mp (hS hne) (Classical.choose_spec hex) hi
  let r' : Option (Fin m) → ℝ≥0 := fun k ↦ ∑ _ ∈ Finset.univ.filter (fun i ↦ f i = k), p
  have hcomp : (fun y (j : Fin m) ↦ y (some j)) ∘ FunOnFinite.map (M := ℕ) f =
      fun (x : Fin n → ℕ) (j : Fin m) ↦ ∑ i ∈ S j, x i := by
    funext x j
    simp only [Function.comp_apply, FunOnFinite.map_apply_apply, hf_eq j]
  have hind : iIndepFun (fun (j : Fin m) (y : Option (Fin m) → ℕ) ↦ y (some j))
      (Measure.pi fun k ↦ poissonMeasure (r' k)) :=
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).precomp (Option.some_injective _)
  rw [← hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    TauCeti.Probability.map_funOnFinite_map_pi_poissonMeasure f (fun _ ↦ p),
    hind.map_fun_eq_pi_map (fun j ↦ (measurable_pi_apply (some j)).aemeasurable)]
  refine congrArg Measure.pi (funext fun j ↦ ?_)
  rw [(measurePreserving_eval (fun k ↦ poissonMeasure (r' k)) (some j)).map_eq]
  simp [r', hf_eq j]

/-- Arratia–Goldstein–Gordon / Chen–Stein functional Poisson approximation for disjoint block sums
of i.i.d. `Ber(1, 0, p)` variables (`Z j ~ Poisson((S j).card * p)`): TV error `≤ n * p ^ 2`. -/
theorem iid_bernoulli_poisson_functional_tv_le {n m : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    (p : ℝ≥0) (hp : p ≤ 1)
    (S : Fin m → Finset (Fin n)) (hS : Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)))
    (Xhat : Fin n → Ω → ℕ)
    (hXhat_law : ∀ i, HasLaw (Xhat i) (bernoulliMeasure (1 : ℕ) 0 ⟨(p : ℝ), p.coe_nonneg, hp⟩) P)
    (hXhat_indep : iIndepFun Xhat P) (Z : Fin m → Ω' → ℕ)
    (hZ_law : ∀ j, HasLaw (Z j) (poissonMeasure ((S j).card * p)) P')
    (hZ_indep : iIndepFun Z P') {h : (Fin m → ℕ) → ℝ} (hh : ∀ v, h v ∈ Set.Icc (0 : ℝ) 1) :
    |∫ ω', h (fun j ↦ Z j ω') ∂P' - ∫ ω, h (fun j ↦ ∑ i ∈ S j, Xhat i ω) ∂P| ≤
      (n : ℝ) * (p : ℝ) ^ 2 := by
  let bernP : Measure ℕ := bernoulliMeasure (1 : ℕ) 0 ⟨(p : ℝ), p.coe_nonneg, hp⟩
  have hZ_pi := (hZ_indep.hasLaw_pi hZ_law).integral_comp
    (f := h) Measurable.of_discrete.aestronglyMeasurable
  have hX_pi := (hXhat_indep.hasLaw_pi hXhat_law).integral_comp
    (f := fun x : Fin n → ℕ ↦ h (fun j ↦ ∑ i ∈ S j, x i))
    Measurable.of_discrete.aestronglyMeasurable
  dsimp only [Function.comp_def] at hZ_pi hX_pi
  rw [hZ_pi, hX_pi, ← map_sum_disjoint_pi_poissonMeasure p S hS,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  refine (abs_integral_pi_sub_pi_le (δ := fun _ ↦ (p : ℝ) ^ 2) (fun _ g _ hg ↦ ?_)
    Measurable.of_discrete fun _ ↦ hh _).trans_eq (by simp)
  rw [show ∫ k, g k ∂(bernoulliMeasure (1 : ℕ) 0 ⟨(p : ℝ), p.coe_nonneg, hp⟩) =
      (1 - (p : ℝ)) * g 0 + (p : ℝ) * g 1 from by
    rw [integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    ring, abs_sub_comm]
  exact bernoulli_poisson_tv_le p hg

/-- General-rate variant of `iid_bernoulli_poisson_functional_tv_le` adding the Poisson rate
mismatch `∑ j, |(rate j : ℝ) - (S j).card * p|`. -/
theorem iid_bernoulli_poisson_functional_tv_le_of_rates {n m : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    (p : ℝ≥0) (hp : p ≤ 1)
    (S : Fin m → Finset (Fin n)) (hS : Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)))
    (Xhat : Fin n → Ω → ℕ)
    (hXhat_law : ∀ i, HasLaw (Xhat i) (bernoulliMeasure (1 : ℕ) 0 ⟨(p : ℝ), p.coe_nonneg, hp⟩) P)
    (hXhat_indep : iIndepFun Xhat P) (rate : Fin m → ℝ≥0) (Z : Fin m → Ω' → ℕ)
    (hZ_law : ∀ j, HasLaw (Z j) (poissonMeasure (rate j)) P') (hZ_indep : iIndepFun Z P')
    {h : (Fin m → ℕ) → ℝ} (hh : ∀ v, h v ∈ Set.Icc (0 : ℝ) 1) :
    |∫ ω', h (fun j ↦ Z j ω') ∂P' - ∫ ω, h (fun j ↦ ∑ i ∈ S j, Xhat i ω) ∂P| ≤
      (n : ℝ) * (p : ℝ) ^ 2 + ∑ j : Fin m, |(rate j : ℝ) - ((S j).card : ℝ) * (p : ℝ)| := by
  let μ_poi := Measure.pi (fun j : Fin m ↦ poissonMeasure ((S j).card * p))
  have hrate_diff : |∫ ω', h (fun j ↦ Z j ω') ∂P' - ∫ z, h z ∂μ_poi| ≤
      ∑ j : Fin m, |(rate j : ℝ) - ((S j).card : ℝ) * (p : ℝ)| := by
    have hZ_pi := (hZ_indep.hasLaw_pi hZ_law).integral_comp
      (f := h) Measurable.of_discrete.aestronglyMeasurable
    dsimp only [Function.comp_def] at hZ_pi
    rw [hZ_pi]
    exact (abs_integral_pi_sub_pi_le
      (δ := fun j ↦ |(rate j : ℝ) - (((S j).card * p : ℝ≥0) : ℝ)|)
      (fun j _ _ hg ↦ poissonMeasure_rate_perturbation_le (rate j) ((S j).card * p) hg)
      Measurable.of_discrete hh).trans_eq (by simp)
  have hbern_diff := iid_bernoulli_poisson_functional_tv_le p hp S hS Xhat hXhat_law hXhat_indep
    (Z := fun j (z : Fin m → ℕ) ↦ Function.eval j z)
    (fun j ↦ (measurePreserving_eval (fun j ↦ poissonMeasure ((S j).card * p)) j).hasLaw)
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id) hh
  linarith [abs_sub_le (∫ ω', h (fun j ↦ Z j ω') ∂P') (∫ z, h z ∂μ_poi)
    (∫ ω, h (fun j ↦ ∑ i ∈ S j, Xhat i ω) ∂P)]

/-! ### 2. Stationary `{0, 1}`-process block decorrelation inequality -/

private lemma stationary_one_step_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → Ω} (hF : MeasurePreserving F μ μ)
    {E : Set Ω} (hE : MeasurableSet E) (p : ℕ) (hp : 1 ≤ p) {r1 : ℕ → ℝ} (n : ℕ)
    (hdec : ∀ l ≤ n - p, ∀ g : (Fin (l + 1) → ℕ) → ℝ, (∀ v, 0 ≤ g v ∧ g v ≤ 1) →
      |∫ ω, ((Set.indicator E (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) *
          g (fun j ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[p + j.val] ω)) ∂μ -
        (μ.real E) *
          ∫ ω, g (fun j ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[p + j.val] ω)) ∂μ| ≤ r1 l)
    {m : ℕ} (hm : m ≤ n) (g : (Fin m → ℕ) → ℝ) (hg : ∀ v, 0 ≤ g v ∧ g v ≤ 1) :
    |∫ ω, ((Set.indicator E (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) *
        g (fun i ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[i.val + 1] ω)) ∂μ -
      (μ.real E) *
        ∫ ω, g (fun i ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[i.val + 1] ω)) ∂μ| ≤
      (if p ≤ m then r1 (m - p) else 0) +
        μ.real (E ∩ ⋃ j ∈ Finset.Ico 1 p, F^[j] ⁻¹' E) + (p : ℝ) * (μ.real E) ^ 2 := by
  let X : ℕ → Ω → ℕ := fun i ω ↦ Set.indicator E (fun _ ↦ 1) (F^[i] ω)
  have hXm (i : ℕ) : Measurable (X i) :=
    .indicator measurable_const ((hF.iterate i).measurable hE)
  let q := min (p - 1) m
  let B : Set Ω := ⋃ j ∈ Finset.Ico 1 p, F^[j] ⁻¹' E
  let tailVec : Ω → (Fin m → ℕ) := fun ω i ↦ if i.val < q then 0 else X (i.val + 1) ω
  have hGm : Measurable (fun ω ↦ g (fun i : Fin m ↦ X (i.val + 1) ω)) :=
    Measurable.of_discrete.comp (Measurable.of_eval fun i ↦ hXm (i.val + 1))
  have htm : Measurable (fun ω ↦ g (tailVec ω)) := Measurable.of_discrete.comp
    (Measurable.of_eval fun i ↦ by by_cases hi : i.val < q <;> simp [tailVec, hi, hXm])
  have hBm : MeasurableSet B :=
    Finset.measurableSet_biUnion _ fun j _ ↦ (hF.iterate j).measurable hE
  -- Step 1: Bound the pointwise truncation error `|g(X₁,…,Xₘ) - g(tailVec)|` by `1_B`.
  have hdiff (ω : Ω) :
      |g (fun i ↦ X (i.val + 1) ω) - g (tailVec ω)| ≤ Set.indicator B (fun _ ↦ (1 : ℝ)) ω := by
    by_cases h0 : ∀ i : Fin m, i.val < q → X (i.val + 1) ω = 0
    · rw [show (fun i : Fin m ↦ X (i.val + 1) ω) = tailVec ω from funext fun i ↦ by
          dsimp [tailVec]
          split_ifs with hi
          · exact h0 i hi
          · rfl, sub_self, abs_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · push Not at h0
      obtain ⟨i, hi_lt, hi_ne⟩ := h0
      have hi_lt' : i.val < p - 1 := lt_of_lt_of_le hi_lt (min_le_left _ _)
      have hmem : ω ∈ B := Set.mem_iUnion₂.mpr ⟨i.val + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by
          rw [Set.mem_preimage]
          by_contra hnot
          exact hi_ne (by simpa [X] using Set.indicator_of_notMem hnot (fun _ ↦ (1 : ℕ)))⟩
      rw [Set.indicator_of_mem hmem, abs_le]
      constructor <;>
        linarith [(hg fun i ↦ X (i.val + 1) ω).1, (hg fun i ↦ X (i.val + 1) ω).2,
          (hg (tailVec ω)).1, (hg (tailVec ω)).2]
  have hB_le : μ.real B ≤ (p : ℝ) * μ.real E :=
    (measureReal_biUnion_finset_le _ _).trans_eq
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [measureReal_def, (hF.iterate j).measure_preimage hE.nullMeasurableSet,
          ← measureReal_def])
    |>.trans (by
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) measureReal_nonneg)
  -- Step 2: Estimate the two truncation errors and the decorrelated tail covariance.
  have hT1 : |∫ ω, (X 0 ω : ℝ) * g (fun i ↦ X (i.val + 1) ω) ∂μ -
      ∫ ω, (X 0 ω : ℝ) * g (tailVec ω) ∂μ| ≤ μ.real (E ∩ B) := by
    have hi {f : Ω → ℝ} (hfm : Measurable f) (hfb : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
        Integrable (fun ω ↦ (X 0 ω : ℝ) * f ω) μ :=
      integrable_of_mem_Icc ((Measurable.of_discrete.comp (hXm 0)).mul hfm).aestronglyMeasurable
        fun ω ↦ mul_mem_Icc (indicator_natCast_mem_Icc E ω) (hfb ω)
    rw [← integral_sub (hi hGm fun _ ↦ hg _) (hi htm fun _ ↦ hg _)]
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
      abs_nonneg _) (hi (measurable_const.indicator hBm) fun _ ↦ ⟨Set.indicator_nonneg
        (fun _ _ ↦ zero_le_one) _, Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _⟩)
      (ae_of_all _ fun ω ↦ by
        dsimp only
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hdiff ω) (Nat.cast_nonneg _))).trans_eq ?_)
    rw [show (fun ω ↦ (X 0 ω : ℝ) * Set.indicator B (fun _ ↦ (1 : ℝ)) ω) =
        Set.indicator (E ∩ B) (1 : Ω → ℝ) from funext fun ω ↦ by
      by_cases hωE : ω ∈ E <;> by_cases hωB : ω ∈ B <;> simp [X, hωE, hωB],
      integral_indicator_one (hE.inter hBm)]
  have hT2 : |(μ.real E) * ∫ ω, g (fun i ↦ X (i.val + 1) ω) ∂μ -
      (μ.real E) * ∫ ω, g (tailVec ω) ∂μ| ≤ (p : ℝ) * (μ.real E) ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
    have hle_B : |∫ ω, g (fun i ↦ X (i.val + 1) ω) ∂μ - ∫ ω, g (tailVec ω) ∂μ| ≤ μ.real B := by
      rw [← integral_sub (integrable_of_mem_Icc hGm.aestronglyMeasurable fun _ ↦ hg _)
        (integrable_of_mem_Icc htm.aestronglyMeasurable fun _ ↦ hg _)]
      exact abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _) ((integrable_const (μ := μ) (1 : ℝ)).indicator hBm)
        (ae_of_all _ hdiff)).trans_eq (integral_indicator_one hBm))
    nlinarith [measureReal_nonneg (μ := μ) (s := E)]
  have hT3 : |∫ ω, (X 0 ω : ℝ) * g (tailVec ω) ∂μ - (μ.real E) * ∫ ω, g (tailVec ω) ∂μ| ≤
      if p ≤ m then r1 (m - p) else 0 := by
    by_cases hpm : p ≤ m
    · simp only [hpm, ↓reduceIte]
      have hq : q = p - 1 := min_eq_left (by omega)
      let gs : (Fin (m - p + 1) → ℕ) → ℝ := fun v ↦
        g (fun i : Fin m ↦ if hi : i.val < p - 1 then 0 else v ⟨i.val - (p - 1), by omega⟩)
      have heq (ω : Ω) : g (tailVec ω) = gs (fun j ↦ X (p + j.val) ω) := by
        dsimp [gs]
        congr 1
        funext i
        dsimp [tailVec]
        rw [hq]
        split_ifs
        · rfl
        · rw [show p + (i.val - (p - 1)) = i.val + 1 by omega]
      simp_rw [heq]
      exact hdec (m - p) (Nat.sub_le_sub_right hm p) gs fun _ ↦ hg _
    · simp only [hpm, ↓reduceIte]
      have hq : q = m := min_eq_right (by omega)
      have hc (ω : Ω) : tailVec ω = 0 := funext fun i ↦ by
        dsimp [tailVec]
        rw [hq, ite_eq_left_iff.mpr fun h ↦ (h i.isLt).elim]
      have hEX0 : ∫ ω, (X 0 ω : ℝ) ∂μ = μ.real E := by
        rw [show (fun ω ↦ (X 0 ω : ℝ)) = Set.indicator E (1 : Ω → ℝ) from funext fun ω ↦ by
            by_cases hm : ω ∈ E <;> simp [X, hm],
          integral_indicator_one hE]
      simp_rw [hc, integral_mul_const, integral_const, probReal_univ, one_smul, hEX0, sub_self,
        abs_zero]
      exact le_rfl
  have ht1 := abs_sub_le (∫ ω, (X 0 ω : ℝ) * g (fun i ↦ X (i.val + 1) ω) ∂μ)
    (∫ ω, (X 0 ω : ℝ) * g (tailVec ω) ∂μ) ((μ.real E) * ∫ ω, g (fun i ↦ X (i.val + 1) ω) ∂μ)
  have ht2 := abs_sub_le (∫ ω, (X 0 ω : ℝ) * g (tailVec ω) ∂μ)
    ((μ.real E) * ∫ ω, g (tailVec ω) ∂μ) ((μ.real E) * ∫ ω, g (fun i ↦ X (i.val + 1) ω) ∂μ)
  rw [abs_sub_comm ((μ.real E) * ∫ ω, g (tailVec ω) ∂μ)] at ht2
  change |∫ ω, (X 0 ω : ℝ) * g (fun i ↦ X (i.val + 1) ω) ∂μ -
    (μ.real E) * ∫ ω, g (fun i ↦ X (i.val + 1) ω) ∂μ| ≤ _
  linarith

private lemma stationary_hybrid_step_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure P']
    {F : Ω → Ω} (hF : MeasurePreserving F μ μ) {E : Set Ω} (hE : MeasurableSet E)
    (Xhat : ℕ → Ω' → ℕ) (hXhat_meas : ∀ i, AEMeasurable (Xhat i) P')
    (hXhat_indep : iIndepFun Xhat P') (hXhat_val : ∀ i ω', Xhat i ω' = 0 ∨ Xhat i ω' = 1)
    (hXhat_prob : ∀ i, P'.real {ω' | Xhat i ω' = 1} = μ.real E)
    {n p : ℕ} (hp1 : 1 ≤ p) {r1 : ℕ → ℝ}
    (hdec : ∀ l ≤ n - p, ∀ g : (Fin (l + 1) → ℕ) → ℝ, (∀ v, 0 ≤ g v ∧ g v ≤ 1) →
      |∫ ω, ((Set.indicator E (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) *
          g (fun j ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[p + j.val] ω)) ∂μ -
        (μ.real E) *
          ∫ ω, g (fun j ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[p + j.val] ω)) ∂μ| ≤ r1 l)
    {h : (Fin n → ℕ) → ℝ} (hh : ∀ v, 0 ≤ h v ∧ h v ≤ 1)
    (k : ℕ) (hkn : k < n) :
    let X : ℕ → Ω → ℕ := fun i ω ↦ Set.indicator E (fun _ ↦ 1) (F^[i] ω)
    let W : ℕ → Ω × Ω' → (Fin n → ℕ) := fun m z j ↦
      if j.val < m then Xhat (j.val + 1) z.2 else X (j.val + 1) z.1
    |∫ z, h (W k z) ∂(μ.prod P') - ∫ z, h (W (k + 1) z) ∂(μ.prod P')| ≤
      2 * ((if p ≤ n - (k + 1) then r1 (n - (k + 1) - p) else 0) +
        μ.real (E ∩ ⋃ j ∈ Finset.Ico 1 p, F^[j] ⁻¹' E) + (p : ℝ) * (μ.real E) ^ 2) := by
  let X : ℕ → Ω → ℕ := fun i ω ↦ Set.indicator E (fun _ ↦ 1) (F^[i] ω)
  have hXm (i : ℕ) : Measurable (X i) :=
    .indicator measurable_const ((hF.iterate i).measurable hE)
  let Q : Measure (Ω × Ω') := μ.prod P'
  let B : Set Ω := E ∩ ⋃ j ∈ Finset.Ico 1 p, F^[j] ⁻¹' E
  let W : ℕ → Ω × Ω' → (Fin n → ℕ) := fun m z j ↦
    if j.val < m then Xhat (j.val + 1) z.2 else X (j.val + 1) z.1
  let patch : Ω → Ω' → ℕ → (Fin n → ℕ) := fun ω ω' x j ↦
    if j.val < k then Xhat (j.val + 1) ω' else if j.val = k then x else X (j.val + 1) ω
  let Φ : ℕ → Ω × Ω' → ℝ := fun b z ↦ h (patch z.1 z.2 b)
  -- Step 1: Establish integrability of `W` and `Φ` sections on `μ × P'`.
  have hhW (m : ℕ) : Integrable (fun z ↦ h (W m z)) Q := integrable_of_mem_Icc
    (Measurable.of_discrete.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j ↦ by
      dsimp [W]
      split_ifs
      · exact (hXhat_meas _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      · exact (hXm _).aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).aestronglyMeasurable fun _ ↦ hh _
  have hΦ (b : ℕ) : Integrable (Φ b) Q := integrable_of_mem_Icc
    (Measurable.of_discrete.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j ↦ by
      dsimp [patch]
      split_ifs
      · exact (hXhat_meas _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      · exact aemeasurable_const
      · exact (hXm _).aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).aestronglyMeasurable fun _ ↦ hh _
  have hXΦ (b : ℕ) : Integrable (fun z : Ω × Ω' ↦ (X (k + 1) z.1 : ℝ) * Φ b z) Q :=
    integrable_of_mem_Icc (((Measurable.of_discrete.comp (hXm (k + 1))).aemeasurable
      |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).aestronglyMeasurable.mul
      (hΦ b).aestronglyMeasurable) fun _ ↦ mul_mem_Icc (indicator_natCast_mem_Icc E _) (hh _)
  have hXhΦ (b : ℕ) : Integrable (fun z : Ω × Ω' ↦ (Xhat (k + 1) z.2 : ℝ) * Φ b z) Q :=
    integrable_of_mem_Icc ((Measurable.of_discrete.comp_aemeasurable
      ((hXhat_meas (k + 1)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).aestronglyMeasurable.mul (hΦ b).aestronglyMeasurable)
      fun _ ↦ mul_mem_Icc (ind01_mem_Icc _ (hXhat_val _ _)) (hh _)
  -- Step 2: Expand slot `k` into `b = 0, 1` branches via `f(x) = f(0) + x(f(1) - f(0))`.
  have hpt (z : Ω × Ω') : h (W k z) - h (W (k + 1) z) =
      ((X (k + 1) z.1 : ℝ) * Φ 1 z - (Xhat (k + 1) z.2 : ℝ) * Φ 1 z) -
        ((X (k + 1) z.1 : ℝ) * Φ 0 z - (Xhat (k + 1) z.2 : ℝ) * Φ 0 z) := by
    have hd (x : ℕ) (hx : x = 0 ∨ x = 1) : h (patch z.1 z.2 x) =
        Φ 0 z + (x : ℝ) * (Φ 1 z - Φ 0 z) := by rcases hx with rfl | rfl <;> simp [Φ]
    have hWk : W k z = patch z.1 z.2 (X (k + 1) z.1) := funext fun j ↦ by
      dsimp [W, patch]
      rcases lt_trichotomy j.val k with h1 | h1 | h1
      · simp [h1]
      · simp [h1]
      · simp [show ¬ j.val < k by omega, show ¬ j.val = k by omega]
    have hWk1 : W (k + 1) z = patch z.1 z.2 (Xhat (k + 1) z.2) := funext fun j ↦ by
      dsimp [W, patch]
      rcases lt_trichotomy j.val k with h1 | h1 | h1
      · simp [h1, show j.val < k + 1 by omega]
      · simp [h1]
      · simp [show ¬ j.val < k by omega, show ¬ j.val = k by omega, show ¬ j.val < k + 1 by omega]
    have hx1 : X (k + 1) z.1 = 0 ∨ X (k + 1) z.1 = 1 := by
      by_cases hm : F^[k + 1] z.1 ∈ E
      · exact Or.inr (Set.indicator_of_mem hm _)
      · exact Or.inl (Set.indicator_of_notMem hm _)
    rw [hWk, hWk1, hd _ hx1, hd _ (hXhat_val _ _)]
    ring
  -- Step 3: Bound each `b`-branch by conditioning on the prefix and applying one-step bound.
  have hEXh : ∫ ω', (Xhat (k + 1) ω' : ℝ) ∂P' = μ.real E := by
    let pE : I := ⟨μ.real E, measureReal_nonneg, measureReal_le_one⟩
    have hcomp : (fun ω' ↦ (Xhat (k + 1) ω' : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ Xhat (k + 1) := rfl
    rw [hcomp, (hasLaw_bernoulliMeasure_of_zero_or_one (hXhat_meas (k + 1))
      (ae_of_all _ (hXhat_val _))
      (show P'.real {ω' | Xhat (k + 1) ω' = 1} = (pE : ℝ) from hXhat_prob _)).integral_comp
        Measurable.of_discrete.aestronglyMeasurable]
    simp [integral_bernoulliMeasure, pE]
  have hbr (b : ℕ) :
      |∫ z, ((X (k + 1) z.1 : ℝ) * Φ b z - (Xhat (k + 1) z.2 : ℝ) * Φ b z) ∂Q| ≤
        (if p ≤ n - (k + 1) then r1 (n - (k + 1) - p) else 0) +
          μ.real B + (p : ℝ) * (μ.real E) ^ 2 := by
    let Ψ : (Fin k → ℕ) → ℝ := fun u ↦ ∫ ω, h (fun j : Fin n ↦
      if hj : j.val < k then u ⟨j.val, hj⟩ else if j.val = k then b else X (j.val + 1) ω) ∂μ
    have hInd : IndepFun (fun ω' ↦ (Xhat (k + 1) ω' : ℝ)) (fun ω' ↦ ∫ ω, Φ b (ω, ω') ∂μ) P' := by
      let S2 := Finset.image (fun j : Fin k ↦ j.val + 1) Finset.univ
      have hdisj : Disjoint ({k + 1} : Finset ℕ) S2 := by
        rw [Finset.disjoint_singleton_left, Finset.mem_image]
        rintro ⟨j, _, hj⟩
        omega
      rw [show (fun ω' ↦ (Xhat (k + 1) ω' : ℝ)) = (fun (v : ({k + 1} : Finset ℕ) → ℕ) ↦
            (v ⟨k + 1, by simp⟩ : ℝ)) ∘ (fun ω' i ↦ Xhat i ω') from rfl,
        show (fun ω' ↦ ∫ ω, Φ b (ω, ω') ∂μ) = (fun (v : S2 → ℕ) ↦ Ψ (fun j : Fin k ↦
          v ⟨j.val + 1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)) ∘
            (fun ω' i ↦ Xhat i ω') from rfl]
      exact (hXhat_indep.indepFun_finset₀ {k + 1} S2 hdisj hXhat_meas).comp
        Measurable.of_discrete Measurable.of_discrete
    have h2' : ∫ z, (Xhat (k + 1) z.2 : ℝ) * Φ b z ∂Q =
        ∫ ω', (μ.real E) * (∫ ω, Φ b (ω, ω') ∂μ) ∂P' := by
      rw [integral_prod_symm _ (hXhΦ b), show (∫ ω', ∫ ω, (Xhat (k + 1) (ω, ω').2 : ℝ) *
          Φ b (ω, ω') ∂μ ∂P') = ∫ ω', (Xhat (k + 1) ω' : ℝ) * (∫ ω, Φ b (ω, ω') ∂μ) ∂P' from
        integral_congr_ae (ae_of_all _ fun ω' ↦
          integral_const_mul (Xhat (k + 1) ω' : ℝ) (fun ω ↦ Φ b (ω, ω'))),
        hInd.integral_fun_mul_eq_mul_integral
          (Measurable.of_discrete.comp_aemeasurable (hXhat_meas (k + 1))).aestronglyMeasurable
          ((Measurable.of_discrete (f := Ψ)).comp_aemeasurable
            (AEMeasurable.of_eval fun j : Fin k ↦ hXhat_meas (j.val + 1))).aestronglyMeasurable,
        hEXh, integral_const_mul]
    rw [integral_sub (hXΦ b) (hXhΦ b), integral_prod_symm _ (hXΦ b), h2']
    refine abs_integral_sub_le_const (Integrable.integral_prod_right (hXΦ b))
      ((Integrable.integral_prod_right (hΦ b)).const_mul _) fun ω' ↦ ?_
    let gω' : (Fin (n - (k + 1)) → ℕ) → ℝ := fun v ↦ h (fun j : Fin n ↦
      if h1 : j.val < k then Xhat (j.val + 1) ω'
      else if h2 : j.val = k then b else v ⟨j.val - (k + 1), by omega⟩)
    have hGm : Measurable (fun ω : Ω ↦ gω' (fun i : Fin (n - (k + 1)) ↦ X (i.val + 1) ω)) :=
      Measurable.comp (g := gω') Measurable.of_discrete (Measurable.of_eval fun i ↦ hXm (i.val + 1))
    have hΦ_eq (ω : Ω) : Φ b (ω, ω') = gω' (fun i ↦ X (i.val + 1) (F^[k + 1] ω)) := by
      dsimp [Φ, gω', patch]
      congr 1
      funext j
      split_ifs
      · rfl
      · rfl
      · exact congrArg (Set.indicator E (fun _ ↦ (1 : ℕ))) (by
          rw [← Function.iterate_succ_apply F k ω,
            ← Function.iterate_add_apply F (j.val - (k + 1) + 1) (k + 1),
            show j.val - (k + 1) + 1 + (k + 1) = j.val + 1 by omega])
    rw [show ∫ ω, (X (k + 1) ω : ℝ) * Φ b (ω, ω') ∂μ =
          ∫ ω, (X 0 ω : ℝ) * gω' (fun i ↦ X (i.val + 1) ω) ∂μ from by
        rw [show (fun ω ↦ (X (k + 1) ω : ℝ) * Φ b (ω, ω')) = fun ω ↦
          (X 0 (F^[k + 1] ω) : ℝ) * gω' (fun i ↦ X (i.val + 1) (F^[k + 1] ω)) from funext fun ω ↦ by
            rw [show (X (k + 1) ω : ℝ) = (X 0 (F^[k + 1] ω) : ℝ) by simp [X], hΦ_eq ω]]
        exact (hF.iterate (k + 1)).hasLaw.integral_comp
          ((Measurable.of_discrete.comp (hXm 0)).mul hGm).aestronglyMeasurable,
      show ∫ ω, Φ b (ω, ω') ∂μ = ∫ ω, gω' (fun i ↦ X (i.val + 1) ω) ∂μ from by
        rw [show (fun ω ↦ Φ b (ω, ω')) = fun ω ↦ gω' (fun i ↦ X (i.val + 1) (F^[k + 1] ω)) from
          funext hΦ_eq]
        exact (hF.iterate (k + 1)).hasLaw.integral_comp hGm.aestronglyMeasurable]
    exact stationary_one_step_bound hF hE p hp1 n hdec (Nat.sub_le n (k + 1)) gω' fun _ ↦ hh _
  dsimp only
  change |∫ z, h (W k z) ∂Q - ∫ z, h (W (k + 1) z) ∂Q| ≤ _
  rw [← integral_sub (hhW k) (hhW (k + 1)), show ∫ z, (h (W k z) - h (W (k + 1) z)) ∂Q =
      (∫ z, ((X (k + 1) z.1 : ℝ) * Φ 1 z - (Xhat (k + 1) z.2 : ℝ) * Φ 1 z) ∂Q) -
        (∫ z, ((X (k + 1) z.1 : ℝ) * Φ 0 z - (Xhat (k + 1) z.2 : ℝ) * Φ 0 z) ∂Q) from by
    simpa only [Pi.sub_apply, hpt] using
      integral_sub ((hXΦ 1).sub (hXhΦ 1)) ((hXΦ 0).sub (hXhΦ 0))]
  exact (abs_sub _ _).trans (by linarith [hbr 1, hbr 0])

private lemma stationary_sum_r1_le {n p : ℕ} (hpn : p ≤ n) {r1 : ℕ → ℝ} (hr1_nn : ∀ l, 0 ≤ r1 l) :
    ∑ k ∈ Finset.range n, (if p ≤ n - (k + 1) then r1 (n - (k + 1) - p) else 0) ≤
      ∑ l ∈ Finset.range (n - p + 1), r1 l := by
  conv_lhs => rw [← Nat.sub_add_cancel hpn, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range p, (if p ≤ (n - p + p) - (n - p + x + 1)
      then r1 ((n - p + p) - (n - p + x + 1) - p) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_range] at hx
      split_ifs <;> [omega; rfl]
  have hpos : ∑ k ∈ Finset.range (n - p), (if p ≤ n - p + p - (k + 1)
      then r1 (n - p + p - (k + 1) - p) else 0) = ∑ l ∈ Finset.range (n - p), r1 l := by
    rw [← Finset.sum_range_reflect r1 (n - p)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    split_ifs <;> [congr 1; skip] <;> omega
  rw [h0, add_zero, hpos]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
    fun l _ _ ↦ hr1_nn l

/-- Stationary `{0, 1}`-process block decorrelation inequality (Su–Bunimovich 2022)
comparing `X i = 1_E ∘ F^[i]` with an i.i.d. process `Xhat` of matched marginal `μ.real E`. -/
theorem abs_integral_stationary_sub_iid_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P']
    {F : Ω → Ω} (hF : MeasurePreserving F μ μ) {E : Set Ω} (hE : MeasurableSet E)
    (Xhat : ℕ → Ω' → ℕ) (hXhat_meas : ∀ i, AEMeasurable (Xhat i) P')
    (hXhat_indep : iIndepFun Xhat P') (hXhat_val : ∀ i ω', Xhat i ω' = 0 ∨ Xhat i ω' = 1)
    (hXhat_prob : ∀ i, P'.real {ω' | Xhat i ω' = 1} = μ.real E)
    {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n) {r1 : ℕ → ℝ} (hr1_nn : ∀ l, 0 ≤ r1 l)
    (hdec : ∀ l ≤ n - p, ∀ g : (Fin (l + 1) → ℕ) → ℝ, (∀ v, 0 ≤ g v ∧ g v ≤ 1) →
      |∫ ω, ((Set.indicator E (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) *
          g (fun j ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[p + j.val] ω)) ∂μ -
        (μ.real E) *
          ∫ ω, g (fun j ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[p + j.val] ω)) ∂μ| ≤ r1 l)
    {h : (Fin n → ℕ) → ℝ} (hh : ∀ v, 0 ≤ h v ∧ h v ≤ 1) :
    |∫ ω, h (fun j : Fin n ↦ Set.indicator E (fun _ ↦ 1) (F^[j.val + 1] ω)) ∂μ -
        ∫ ω', h (fun j : Fin n ↦ Xhat (j.val + 1) ω') ∂P'| ≤
      2 * (∑ l ∈ Finset.range (n - p + 1), r1 l)
        + 2 * (n : ℝ) * μ.real (E ∩ ⋃ j ∈ Finset.Ico 1 p, F^[j] ⁻¹' E)
        + 2 * (p : ℝ) * (n : ℝ) * (μ.real E) ^ 2 := by
  let X : ℕ → Ω → ℕ := fun i ω ↦ Set.indicator E (fun _ ↦ 1) (F^[i] ω)
  have hXm (i : ℕ) : Measurable (X i) :=
    .indicator measurable_const ((hF.iterate i).measurable hE)
  let Q : Measure (Ω × Ω') := μ.prod P'
  let B : Set Ω := E ∩ ⋃ j ∈ Finset.Ico 1 p, F^[j] ⁻¹' E
  let W : ℕ → Ω × Ω' → (Fin n → ℕ) := fun k z j ↦
    if j.val < k then Xhat (j.val + 1) z.2 else X (j.val + 1) z.1
  -- Step 1: Identify the endpoints `W 0` and `W n` with the stationary and i.i.d. integrals.
  have hhW (k : ℕ) : Integrable (fun z ↦ h (W k z)) Q := integrable_of_mem_Icc
    (Measurable.of_discrete.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j ↦ by
      dsimp [W]
      split_ifs
      · exact (hXhat_meas _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      · exact (hXm _).aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).aestronglyMeasurable fun _ ↦ hh _
  have hW0 : ∫ z, h (W 0 z) ∂Q = ∫ ω, h (fun j : Fin n ↦ X (j.val + 1) ω) ∂μ := by
    have hf : (fun z : Ω × Ω' ↦ h (W 0 z)) = fun z ↦ h (fun j : Fin n ↦ X (j.val + 1) z.1) := rfl
    rw [hf, integral_prod _ (hf ▸ hhW 0)]
    simp
  have hWn : ∫ z, h (W n z) ∂Q = ∫ ω', h (fun j : Fin n ↦ Xhat (j.val + 1) ω') ∂P' := by
    have hf : (fun z : Ω × Ω' ↦ h (W n z)) = fun z ↦ h (fun j : Fin n ↦ Xhat (j.val + 1) z.2) :=
      funext fun z ↦ congrArg h (funext fun j ↦ by simp [W, j.isLt])
    rw [hf, integral_prod_symm _ (hf ▸ hhW n)]
    simp
  -- Step 2: Telescope across the `n` hybrid steps and sum the decorrelation bounds.
  have hstep (k : ℕ) (hk : k ∈ Finset.range n) :=
    stationary_hybrid_step_le hF hE Xhat hXhat_meas hXhat_indep hXhat_val hXhat_prob hp1 hdec hh
      k (Finset.mem_range.mp hk)
  have hr1_sum := stationary_sum_r1_le hpn hr1_nn
  rw [← hW0, ← hWn, show ∫ z, h (W 0 z) ∂Q - ∫ z, h (W n z) ∂Q =
      ∑ k ∈ Finset.range n, (∫ z, h (W k z) ∂Q - ∫ z, h (W (k + 1) z) ∂Q) from by
    simpa only [Nat.add_zero] using (Finset.sum_range_sub' (fun k ↦ ∫ z, h (W k z) ∂Q) n).symm]
  calc |∑ k ∈ Finset.range n, (∫ z, h (W k z) ∂Q - ∫ z, h (W (k + 1) z) ∂Q)|
      ≤ ∑ k ∈ Finset.range n, |∫ z, h (W k z) ∂Q - ∫ z, h (W (k + 1) z) ∂Q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, (2 * (if p ≤ n - (k + 1) then r1 (n - (k + 1) - p) else 0) +
          (2 * μ.real B + 2 * ((p : ℝ) * (μ.real E) ^ 2))) :=
        Finset.sum_le_sum fun k hk ↦ (hstep k hk).trans_eq (by ring)
    _ = 2 * (∑ k ∈ Finset.range n, if p ≤ n - (k + 1) then r1 (n - (k + 1) - p) else 0) +
          2 * (n : ℝ) * μ.real B + 2 * (p : ℝ) * (n : ℝ) * (μ.real E) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
    _ ≤ _ := by gcongr

/-! ### 3. Telescoping subset and marginal perturbation inequalities -/

/-- Subset perturbation bound: changing `A` to `A' ⊆ A` changes any `[0, 1]`-valued
functional on `n + 1` iterates by at most `(n + 1) * μ.real (A \ A')`. -/
theorem abs_integral_comp_sub_le_of_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → Ω} (hF : MeasurePreserving F μ μ)
    {A' A : Set Ω} (hA' : MeasurableSet A') (hA : MeasurableSet A) (hsub : A' ⊆ A)
    (n : ℕ) {h : (Fin (n + 1) → ℕ) → ℝ} (hh : ∀ v, 0 ≤ h v ∧ h v ≤ 1) :
    |∫ ω, h (fun j ↦ Set.indicator A' (fun _ ↦ 1) (F^[j.val] ω)) ∂μ -
        ∫ ω, h (fun j ↦ Set.indicator A (fun _ ↦ 1) (F^[j.val] ω)) ∂μ| ≤
      (n + 1 : ℝ) * μ.real (A \ A') := by
  let X' : ℕ → Ω → ℕ := fun i ω ↦ Set.indicator A' (fun _ ↦ 1) (F^[i] ω)
  let X : ℕ → Ω → ℕ := fun i ω ↦ Set.indicator A (fun _ ↦ 1) (F^[i] ω)
  let dInd : Ω → ℝ :=
    fun ω ↦ ∑ j : Fin (n + 1), Set.indicator (A \ A') (fun _ ↦ 1) (F^[j.val] ω)
  have hds (j : Fin (n + 1)) :
      Integrable (fun ω ↦ Set.indicator (A \ A') (fun _ ↦ (1 : ℝ)) (F^[j.val] ω)) μ :=
    (integrable_const (1 : ℝ)).indicator ((hF.iterate j.val).measurable (hA.diff hA'))
  have hdI : ∫ ω, dInd ω ∂μ = (n + 1 : ℝ) * μ.real (A \ A') := by
    dsimp only [dInd]
    rw [integral_finsetSum _ fun j _ ↦ hds j, Finset.sum_congr rfl fun j _ ↦ by
      rw [show (fun ω ↦ Set.indicator (A \ A') (fun _ ↦ (1 : ℝ)) (F^[j.val] ω)) =
          (Set.indicator (A \ A') (fun _ ↦ (1 : ℝ))) ∘ (F^[j.val]) from rfl,
        (hF.iterate j.val).hasLaw.integral_comp
          (measurable_const.indicator (hA.diff hA')).aestronglyMeasurable,
        integral_indicator (hA.diff hA'), setIntegral_const, smul_eq_mul, mul_one]]
    simp [Nat.cast_add]
  have hint {S : Set Ω} (hS : MeasurableSet S) : Integrable
      (fun ω ↦ h (fun (j : Fin (n + 1)) ↦ Set.indicator S (fun _ ↦ (1 : ℕ)) (F^[j.val] ω))) μ :=
    integrable_of_mem_Icc (Measurable.of_discrete.comp (Measurable.of_eval fun j : Fin (n + 1) ↦
      Measurable.indicator measurable_const
        ((hF.iterate j.val).measurable hS))).aestronglyMeasurable
      fun _ ↦ hh _
  rw [← integral_sub (hint hA') (hint hA)]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
    abs_nonneg _) (integrable_finsetSum _ fun j _ ↦ hds j) (ae_of_all _ fun ω ↦ ?_)).trans_eq hdI)
  dsimp only
  by_cases heq : (fun j : Fin (n + 1) ↦ X' j.val ω) = (fun j : Fin (n + 1) ↦ X j.val ω)
  · rw [heq, sub_self, abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin (n + 1), X' j.val ω ≠ X j.val ω := by
      by_contra hnot
      push Not at hnot
      exact heq (funext hnot)
    have hmem : F^[j₀.val] ω ∈ A \ A' := by
      by_cases ha : F^[j₀.val] ω ∈ A <;> by_cases ha' : F^[j₀.val] ω ∈ A'
      · exact (hj₀ (by simp [X', X, ha, ha'])).elim
      · exact ⟨ha, ha'⟩
      · exact (ha (hsub ha')).elim
      · exact (hj₀ (by simp [X', X, ha, ha'])).elim
    have h1 : (1 : ℝ) ≤ dInd ω := by
      simpa only [dInd, Set.indicator_of_mem hmem] using
        Finset.single_le_sum (f := fun j : Fin (n + 1) ↦
          Set.indicator (A \ A') (fun _ ↦ (1 : ℝ)) (F^[j.val] ω))
          (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Finset.mem_univ j₀)
    exact (abs_le.mpr ⟨by linarith [(hh fun j ↦ X' j.val ω).1, (hh fun j ↦ X j.val ω).2],
      by linarith [(hh fun j ↦ X' j.val ω).2, (hh fun j ↦ X j.val ω).1]⟩).trans h1

private lemma integral_iid_fin_eq_pi_bernoulli {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (Y : ℕ → Ω₀ → ℕ)
    (hYm : ∀ i, AEMeasurable (Y i) P₀) (hYi : iIndepFun Y P₀)
    (hYv : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1) (q : I)
    (hYp : ∀ i, P₀.real {ω | Y i ω = 1} = (q : ℝ)) (n : ℕ) (h : (Fin (n + 1) → ℕ) → ℝ) :
    ∫ ω, h (fun j : Fin (n + 1) ↦ Y j.val ω) ∂P₀ =
      ∫ y, h y ∂(Measure.pi fun _ : Fin (n + 1) ↦ bernoulliMeasure (1 : ℕ) 0 q) :=
  ((hYi.precomp Fin.val_injective).hasLaw_pi fun j : Fin (n + 1) ↦
    hasLaw_bernoulliMeasure_of_zero_or_one (hYm j.val) (ae_of_all _ (hYv j.val))
      (hYp j.val)).integral_comp (f := h) Measurable.of_discrete.aestronglyMeasurable

/-- Marginal perturbation bound for i.i.d. `{0, 1}` sequences with probabilities `p' ≤ p`:
discrepancy at most `(n + 1) * (p - p')`. -/
theorem abs_integral_iid_sub_le_of_marginals {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (Xhat' : ℕ → Ω₁ → ℕ) (hXhat'_meas : ∀ i, AEMeasurable (Xhat' i) P₁)
    (hXhat'_indep : iIndepFun Xhat' P₁) (hXhat'_val : ∀ i ω₁, Xhat' i ω₁ = 0 ∨ Xhat' i ω₁ = 1)
    (Xhat : ℕ → Ω₂ → ℕ) (hXhat_meas : ∀ i, AEMeasurable (Xhat i) P₂)
    (hXhat_indep : iIndepFun Xhat P₂) (hXhat_val : ∀ i ω₂, Xhat i ω₂ = 0 ∨ Xhat i ω₂ = 1)
    {p' p : I} (hpp : (p' : ℝ) ≤ p)
    (hprob' : ∀ i, P₁.real {ω₁ | Xhat' i ω₁ = 1} = (p' : ℝ))
    (hprob : ∀ i, P₂.real {ω₂ | Xhat i ω₂ = 1} = (p : ℝ))
    (n : ℕ) {h : (Fin (n + 1) → ℕ) → ℝ} (hh : ∀ v, 0 ≤ h v ∧ h v ≤ 1) :
    |∫ ω₁, h (fun j : Fin (n + 1) ↦ Xhat' j.val ω₁) ∂P₁ -
        ∫ ω₂, h (fun j : Fin (n + 1) ↦ Xhat j.val ω₂) ∂P₂| ≤
      (n + 1 : ℝ) * ((p : ℝ) - (p' : ℝ)) := by
  rw [integral_iid_fin_eq_pi_bernoulli P₁ Xhat' hXhat'_meas hXhat'_indep hXhat'_val p' hprob' n h,
    integral_iid_fin_eq_pi_bernoulli P₂ Xhat hXhat_meas hXhat_indep hXhat_val p hprob n h]
  have hstep : ∀ _ : Fin (n + 1), ∀ g : ℕ → ℝ, Measurable g → (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) →
      |∫ x, g x ∂(bernoulliMeasure (1 : ℕ) 0 p') -
        ∫ x, g x ∂(bernoulliMeasure (1 : ℕ) 0 p)| ≤ (p : ℝ) - (p' : ℝ) := fun _ g _ hg ↦ by
    rw [integral_bernoulliMeasure, integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    rw [show ((p' : ℝ) * g 1 + (1 - (p' : ℝ)) * g 0) - ((p : ℝ) * g 1 + (1 - (p : ℝ)) * g 0) =
        ((p : ℝ) - (p' : ℝ)) * (g 0 - g 1) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hpp)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hpp)
      (abs_le.mpr ⟨by linarith [(hg 0).1, (hg 1).2], by linarith [(hg 0).2, (hg 1).1]⟩)
  exact (abs_integral_pi_sub_pi_le hstep Measurable.of_discrete fun v ↦ hh v).trans_eq
    (by simp [Nat.cast_add]; ring)

/-! ### 4. Borel–Cantelli density and Schur–Borel–Cantelli intersection lemmas -/

/-- Abstract Borel–Cantelli density lemma: summable tail bounds yield `M j q < ε j` eventually
`ν`-almost everywhere. -/
theorem ae_eventually_le_of_weak_type_summable {Q : Type*} [MeasurableSpace Q] {ν : Measure Q}
    {M : ℕ → Q → ℝ} {ε a : ℕ → ℝ} (ha : Summable a)
    (hbound : ∀ j, ν {q | ε j ≤ M j q} ≤ ENNReal.ofReal (a j)) :
    ∀ᵐ q ∂ν, ∃ j₀, ∀ j ≥ j₀, M j q < ε j := by
  filter_upwards [ae_eventually_notMem
    ((tsum_le_tsum hbound).trans_lt ha.tsum_ofReal_lt_top).ne] with q hq
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hq
  exact ⟨j₀, fun j hj ↦ not_le.mp (hj₀ j hj)⟩

/-- Schur–Borel–Cantelli intersection lemma along `r k = (k + 1) ^ (-(4 / u))` (`u > 0`). -/
theorem ae_eventually_inter_le_of_schur_integral {Q : Type*} [MeasurableSpace Q] {ν : Measure Q}
    {u C : ℝ} (hu : 0 < u) {f : ℕ → Q → ℝ} (hf_meas : ∀ k, AEMeasurable (f k) ν)
    (hint : ∀ k, ∫⁻ q, ENNReal.ofReal (f k q) ∂ν ≤
      ENNReal.ofReal (C * (((k + 1 : ℕ) : ℝ) ^ (-(4 / u))) ^ (1 + u))) :
    ∀ᵐ q ∂ν, ∃ k₀, ∀ k ≥ k₀,
      f k q ≤ (((k + 1 : ℕ) : ℝ) ^ (-(4 / u))) ^ (1 + u / 2) := by
  let r : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-(4 / u))
  let ε : ℕ → ℝ := fun k ↦ (r k) ^ (1 + u / 2)
  let a : ℕ → ℝ := fun k ↦ C * ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  have hr_pos (k : ℕ) : 0 < r k := Real.rpow_pos_of_pos (by positivity) _
  have hε_pos (k : ℕ) : 0 < ε k := Real.rpow_pos_of_pos (hr_pos k) _
  have ha_sum : Summable a := ((show (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) =
      fun k ↦ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ from funext fun k ↦ Real.rpow_neg (by positivity) 2) ▸
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr one_lt_two))).mul_left C
  have hbound (k : ℕ) : ν {q | ε k ≤ f k q} ≤ ENNReal.ofReal (a k) := by
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (hε_pos k)).ne'
      ENNReal.ofReal_ne_top).mp ?_
    have h1 := (mul_le_mul_right (measure_mono (show {q | ε k ≤ f k q} ⊆
      {q | ENNReal.ofReal (ε k) ≤ ENNReal.ofReal (f k q)} from fun _ hq ↦
        ENNReal.ofReal_le_ofReal hq)) _).trans ((mul_meas_ge_le_lintegral₀
      (hf_meas k).ennreal_ofReal (ENNReal.ofReal (ε k))).trans (hint k))
    rw [show (r k) ^ (1 + u) = ε k * (r k) ^ (u / 2) from by
        dsimp [ε]
        rw [← Real.rpow_add (hr_pos k)]
        congr 1
        ring,
      show (r k) ^ (u / 2) = ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) from by
        dsimp [r]
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        field_simp [hu.ne']
        norm_num,
      show C * (ε k * ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) = ε k * a k from by dsimp [a]; ring,
      ENNReal.ofReal_mul (hε_pos k).le] at h1
    exact h1
  filter_upwards [ae_eventually_le_of_weak_type_summable ha_sum hbound] with q ⟨k₀, hk₀⟩
  exact ⟨k₀, fun k hk ↦ (hk₀ k hk).le⟩

/-- Uniform-constant corollary of `ae_eventually_inter_le_of_schur_integral`. -/
theorem ae_exists_pos_forall_le_of_schur_integral {Q : Type*} [MeasurableSpace Q] {ν : Measure Q}
    {u C : ℝ} (hu : 0 < u) {f : ℕ → Q → ℝ} (hf_meas : ∀ k, AEMeasurable (f k) ν)
    (hint : ∀ k, ∫⁻ q, ENNReal.ofReal (f k q) ∂ν ≤
      ENNReal.ofReal (C * (((k + 1 : ℕ) : ℝ) ^ (-(4 / u))) ^ (1 + u))) :
    ∀ᵐ q ∂ν, ∃ Cq : ℝ, 0 < Cq ∧ ∀ k : ℕ,
      f k q ≤ Cq * (((k + 1 : ℕ) : ℝ) ^ (-(4 / u))) ^ (1 + u / 2) := by
  filter_upwards [ae_eventually_inter_le_of_schur_integral hu hf_meas hint] with q ⟨k₀, hk₀⟩
  let ε : ℕ → ℝ := fun k ↦ (((k + 1 : ℕ) : ℝ) ^ (-(4 / u))) ^ (1 + u / 2)
  have hε (k : ℕ) : 0 < ε k := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by positivity) _) _
  let Cq : ℝ := 1 + ∑ k ∈ Finset.range k₀, max (f k q) 0 / ε k
  have hCq : 1 ≤ Cq :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ div_nonneg (le_max_right _ _) (hε k).le)
  refine ⟨Cq, lt_of_lt_of_le zero_lt_one hCq, fun k ↦ ?_⟩
  by_cases hk : k₀ ≤ k
  · exact (hk₀ k hk).trans (le_mul_of_one_le_left (hε k).le hCq)
  · exact (div_le_iff₀ (hε k)).mp ((div_le_div_of_nonneg_right (le_max_left _ _) (hε k).le).trans
      ((Finset.single_le_sum (f := fun j ↦ max (f j q) 0 / ε j) (fun j _ ↦ div_nonneg
        (le_max_right _ _) (hε j).le) (Finset.mem_range.mpr (Nat.lt_of_not_ge hk))).trans
        (le_add_of_nonneg_left zero_le_one)))

/-! ### 5. Private non-vacuity checks on `Bool` and `Fin 2` -/

private theorem exists_iid_bernoulli_poisson_functional_tv_witness :
    ∃ (P : Measure (Fin 2 → ℕ)) (P' : Measure (Fin 1 → ℕ))
      (Xhat : Fin 2 → (Fin 2 → ℕ) → ℕ) (Z : Fin 1 → (Fin 1 → ℕ) → ℕ)
      (S : Fin 1 → Finset (Fin 2)) (h : (Fin 1 → ℕ) → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure P' ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) ∧
      (∀ i, HasLaw (Xhat i) (bernoulliMeasure (1 : ℕ) 0 ⟨1 / 2, by norm_num⟩) P) ∧
      iIndepFun Xhat P ∧
      (∀ j, HasLaw (Z j) (poissonMeasure ((S j).card * (1 / 2 : ℝ≥0))) P') ∧
      iIndepFun Z P' ∧ (∀ v, h v ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < |∫ ω', h (fun j ↦ Z j ω') ∂P' - ∫ ω, h (fun j ↦ ∑ i ∈ S j, Xhat i ω) ∂P| ∧
      |∫ ω', h (fun j ↦ Z j ω') ∂P' - ∫ ω, h (fun j ↦ ∑ i ∈ S j, Xhat i ω) ∂P| ≤
        (2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) ^ 2 := by
  let pI : I := ⟨1 / 2, by norm_num⟩
  let p : ℝ≥0 := 1 / 2
  let P : Measure (Fin 2 → ℕ) := Measure.pi (fun _ ↦ bernoulliMeasure (1 : ℕ) 0 pI)
  let S : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let P' : Measure (Fin 1 → ℕ) := Measure.pi (fun j ↦ poissonMeasure ((S j).card * p))
  let Xhat : Fin 2 → (Fin 2 → ℕ) → ℕ := fun i ω ↦ ω i
  let Z : Fin 1 → (Fin 1 → ℕ) → ℕ := fun j ω' ↦ ω' j
  let h : (Fin 1 → ℕ) → ℝ := fun v ↦ if v 0 = 1 then 1 else 0
  have hS : Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) :=
    fun j₁ j₂ h ↦ (h (Subsingleton.elim j₁ j₂)).elim
  have hXl (i : Fin 2) : HasLaw (Xhat i) (bernoulliMeasure (1 : ℕ) 0 pI) P :=
    (measurePreserving_eval (fun _ ↦ bernoulliMeasure (1 : ℕ) 0 pI) i).hasLaw
  have hZl (j : Fin 1) : HasLaw (Z j) (poissonMeasure ((S j).card * p)) P' :=
    (measurePreserving_eval (fun j ↦ poissonMeasure ((S j).card * p)) j).hasLaw
  have hh (v : Fin 1 → ℕ) : h v ∈ Set.Icc (0 : ℝ) 1 := by dsimp [h]; split_ifs <;> norm_num
  have hPoi : ∫ ω', h (fun j ↦ Z j ω') ∂P' = Real.exp (-1) := by
    rw [show (fun ω' : Fin 1 → ℕ ↦ h (fun j ↦ Z j ω')) =
        fun ω' ↦ Set.indicator ({1} : Set ℕ) (1 : ℕ → ℝ) (ω' 0) from funext fun ω' ↦ by
          dsimp [h, Z]
          by_cases h1 : ω' 0 = 1 <;> simp [h1],
      integral_comp_eval (μ := fun j ↦ poissonMeasure ((S j).card * p)) (i := 0)
        Measurable.of_discrete.aestronglyMeasurable,
      integral_indicator_one .of_discrete, poissonMeasure_real_singleton]
    simp [S, p]
  have hBer : ∫ ω, h (fun j ↦ ∑ i ∈ S j, Xhat i ω) ∂P = 1 / 2 := by
    let f1 : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
    let f0 : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    have hi (a b : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k, b k ∈ Set.Icc (0 : ℝ) 1) :
        Integrable (fun ω : Fin 2 → ℕ ↦ ∏ i : Fin 2, if i = 0 then a (ω i) else b (ω i)) P :=
      integrable_of_mem_Icc Measurable.of_discrete.aestronglyMeasurable fun ω ↦ by
        rw [Fin.prod_univ_two]
        exact mul_mem_Icc (by simp [ha]) (by simp [hb])
    rw [show (fun ω : Fin 2 → ℕ ↦ h (fun j ↦ ∑ i ∈ S j, Xhat i ω)) =
          fun ω ↦ (∏ i : Fin 2, if i = 0 then f1 (ω i) else f0 (ω i)) +
            (∏ i : Fin 2, if i = 0 then f0 (ω i) else f1 (ω i)) from funext fun ω ↦ by
        dsimp [h, S, Xhat, f1, f0]
        rw [Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
        simp
        by_cases h0 : ω 0 = 1 <;> by_cases h1 : ω 1 = 1 <;> simp [h0, h1]
        omega,
      integral_add (hi f1 f0 (fun k ↦ by dsimp [f1]; split_ifs <;> norm_num)
        (fun k ↦ by dsimp [f0]; split_ifs <;> norm_num))
        (hi f0 f1 (fun k ↦ by dsimp [f0]; split_ifs <;> norm_num)
          (fun k ↦ by dsimp [f1]; split_ifs <;> norm_num))]
    dsimp only [P]
    rw [integral_fin_nat_prod_eq_prod (E := fun _ : Fin 2 ↦ ℕ)
        (f := fun i k ↦ if i = 0 then f1 k else f0 k),
      integral_fin_nat_prod_eq_prod (E := fun _ : Fin 2 ↦ ℕ)
        (f := fun i k ↦ if i = 0 then f0 k else f1 k), Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, integral_bernoulliMeasure, f1, f0, pI]
    norm_num
  have hpos : 0 < |∫ ω', h (fun j ↦ Z j ω') ∂P' - ∫ ω, h (fun j ↦ ∑ i ∈ S j, Xhat i ω) ∂P| := by
    rw [hPoi, hBer, abs_pos, sub_ne_zero]
    have := (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by linarith [Real.add_one_lt_exp one_ne_zero])
    rw [← Real.exp_neg] at this
    linarith
  exact ⟨P, P', Xhat, Z, S, h, inferInstance, inferInstance, hS, hXl,
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id), hZl,
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id), hh, hpos,
    iid_bernoulli_poisson_functional_tv_le p (by norm_num [p]) S hS Xhat hXl
      (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)) Z hZl
      (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)) hh⟩

private theorem exists_stationary_block_decorrelation_witness :
    ∃ (μ : Measure Bool) (P' : Measure (ℕ → Bool)) (F : Bool → Bool) (E : Set Bool)
      (Xhat : ℕ → (ℕ → Bool) → ℕ) (r1 : ℕ → ℝ) (h : (Fin 2 → ℕ) → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P' ∧
      MeasurePreserving F μ μ ∧ MeasurableSet E ∧
      (∀ i, AEMeasurable (Xhat i) P') ∧ iIndepFun Xhat P' ∧
      (∀ i ω', Xhat i ω' = 0 ∨ Xhat i ω' = 1) ∧
      (∀ i, P'.real {ω' | Xhat i ω' = 1} = μ.real E) ∧ (∀ l, 0 ≤ r1 l) ∧
      (∀ l ≤ 2 - 1, ∀ g : (Fin (l + 1) → ℕ) → ℝ, (∀ v, 0 ≤ g v ∧ g v ≤ 1) →
        |∫ ω, ((Set.indicator E (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) *
            g (fun j ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[1 + j.val] ω)) ∂μ -
          (μ.real E) *
            ∫ ω, g (fun j ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[1 + j.val] ω)) ∂μ| ≤ r1 l) ∧
      (∀ v, 0 ≤ h v ∧ h v ≤ 1) ∧
      0 < |∫ ω, h (fun j : Fin 2 ↦ Set.indicator E (fun _ ↦ 1) (F^[j.val + 1] ω)) ∂μ -
          ∫ ω', h (fun j : Fin 2 ↦ Xhat (j.val + 1) ω') ∂P'| ∧
      |∫ ω, h (fun j : Fin 2 ↦ Set.indicator E (fun _ ↦ 1) (F^[j.val + 1] ω)) ∂μ -
          ∫ ω', h (fun j : Fin 2 ↦ Xhat (j.val + 1) ω') ∂P'| ≤
        2 * (∑ l ∈ Finset.range (2 - 1 + 1), r1 l)
          + 2 * (2 : ℝ) * μ.real (E ∩ ⋃ j ∈ Finset.Ico 1 1, F^[j] ⁻¹' E)
          + 2 * (1 : ℝ) * (2 : ℝ) * (μ.real E) ^ 2 := by
  let pI : I := ⟨1 / 2, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false pI
  let P' : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ μ)
  let F : Bool → Bool := Bool.not
  let E : Set Bool := {true}
  let Xhat : ℕ → (ℕ → Bool) → ℕ := fun i ω' ↦ if ω' i = true then 1 else 0
  let r1 : ℕ → ℝ := fun _ ↦ 1 / 2
  let h : (Fin 2 → ℕ) → ℝ := fun v ↦ if v 0 = v 1 then 1 else 0
  have hF : MeasurePreserving F μ μ := ⟨Measurable.of_discrete, by
    have hσ : unitInterval.toNNReal (σ pI) = unitInterval.toNNReal pI := by
      ext
      simp [pI]
      norm_num
    rw [show μ = bernoulliMeasure true false pI from rfl, map_bernoulliMeasure,
      bernoulliMeasure_def, bernoulliMeasure_def, hσ, add_comm]
    simp [F]⟩
  have hXm (i : ℕ) : AEMeasurable (Xhat i) P' :=
    (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const).aemeasurable
  have hXi : iIndepFun Xhat P' :=
    (iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id).comp
      (fun _ b ↦ if b = true then 1 else 0) fun _ ↦ Measurable.of_discrete
  have hXv (i : ℕ) (ω' : ℕ → Bool) : Xhat i ω' = 0 ∨ Xhat i ω' = 1 := by
    dsimp [Xhat]
    split_ifs <;> simp
  have hXp (i : ℕ) : P'.real {ω' | Xhat i ω' = 1} = μ.real E := by
    rw [show {ω' : ℕ → Bool | Xhat i ω' = 1} = (fun ω' : ℕ → Bool ↦ ω' i) ⁻¹' {true} from
        Set.ext fun ω' ↦ by dsimp [Xhat]; split_ifs with h1 <;> simp [h1],
      measureReal_def, ← Measure.map_apply (measurable_pi_apply i) .of_discrete,
      Measure.infinitePi_map_eval]
    simp [μ, E, pI]
  have hdec (l : ℕ) (_ : l ≤ 2 - 1) (g : (Fin (l + 1) → ℕ) → ℝ) (hg : ∀ v, 0 ≤ g v ∧ g v ≤ 1) :
      |∫ ω, ((Set.indicator E (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) *
          g (fun j ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[1 + j.val] ω)) ∂μ -
        (μ.real E) *
          ∫ ω, g (fun j ↦ Set.indicator E (fun _ ↦ (1 : ℕ)) (F^[1 + j.val] ω)) ∂μ| ≤ r1 l := by
    rw [show μ.real E = 1 / 2 by simp [μ, E, pI]]
    dsimp only [μ, r1]
    rw [integral_bernoulliMeasure, integral_bernoulliMeasure]
    simp only [E, pI, smul_eq_mul, Set.indicator_of_mem (Set.mem_singleton true),
      Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
      Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, abs_le]
    constructor <;> linarith
      [(hg (fun j ↦ Set.indicator {true} (fun _ ↦ 1) (F^[1 + j.val] true))).1,
       (hg (fun j ↦ Set.indicator {true} (fun _ ↦ 1) (F^[1 + j.val] true))).2,
       (hg (fun j ↦ Set.indicator {true} (fun _ ↦ 1) (F^[1 + j.val] false))).1,
       (hg (fun j ↦ Set.indicator {true} (fun _ ↦ 1) (F^[1 + j.val] false))).2]
  have hh (v : Fin 2 → ℕ) : 0 ≤ h v ∧ h v ≤ 1 := by dsimp [h]; split_ifs <;> norm_num
  have hI_stat :
      ∫ ω, h (fun j : Fin 2 ↦ Set.indicator E (fun _ ↦ 1) (F^[j.val + 1] ω)) ∂μ = 0 := by
    simp_rw [show ∀ ω : Bool, h (fun j : Fin 2 ↦ Set.indicator E (fun _ ↦ 1) (F^[j.val + 1] ω)) =
      0 from fun ω ↦ by cases ω <;> simp [h, F, E], integral_zero]
  have hI_iid : ∫ ω', h (fun j : Fin 2 ↦ Xhat (j.val + 1) ω') ∂P' = 1 / 2 := by
    let g2 : Bool × Bool → ℝ := fun z ↦ if z.1 = z.2 then 1 else 0
    rw [show (fun ω' : ℕ → Bool ↦ h (fun j : Fin 2 ↦ Xhat (j.val + 1) ω')) =
          fun ω' ↦ g2 (ω' 1, ω' 2) from funext fun ω' ↦ by
            dsimp [g2, h, Xhat]
            by_cases h1 : ω' 1 = true <;> by_cases h2 : ω' 2 = true <;> simp [h1, h2],
      ← integral_map ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable,
      Measure.infinitePi_map_eval_prod (by decide : (1 : ℕ) ≠ 2),
      integral_prod _ (integrable_of_mem_Icc Measurable.of_discrete.aestronglyMeasurable
        fun z ↦ by dsimp [g2]; split_ifs <;> norm_num)]
    simp only [g2, μ, integral_bernoulliMeasure, pI]
    norm_num
  refine ⟨μ, P', F, E, Xhat, r1, h, inferInstance, inferInstance, hF, .of_discrete, hXm, hXi,
    hXv, hXp, fun _ ↦ by norm_num [r1], hdec, hh, by rw [hI_stat, hI_iid]; norm_num, ?_⟩
  simpa using abs_integral_stationary_sub_iid_le hF .of_discrete Xhat hXm hXi hXv hXp
    (by omega) (by omega) (fun _ ↦ by norm_num [r1]) hdec hh

private theorem exists_schur_borel_cantelli_witness :
    ∃ (ν : Measure Bool) (f : ℕ → Bool → ℝ),
      IsProbabilityMeasure ν ∧ (∀ k, AEMeasurable (f k) ν) ∧
      (∀ k, ∫⁻ q, ENNReal.ofReal (f k q) ∂ν ≤
        ENNReal.ofReal (1 * (((k + 1 : ℕ) : ℝ) ^ (-(4 / (1 : ℝ)))) ^ (1 + (1 : ℝ)))) ∧
      (∀ᵐ q ∂ν, ∃ k₀, ∀ k ≥ k₀,
        f k q ≤ (((k + 1 : ℕ) : ℝ) ^ (-(4 / (1 : ℝ)))) ^ (1 + (1 : ℝ) / 2)) ∧
      (∀ᵐ q ∂ν, ∃ Cq : ℝ, 0 < Cq ∧ ∀ k : ℕ,
        f k q ≤ Cq * (((k + 1 : ℕ) : ℝ) ^ (-(4 / (1 : ℝ)))) ^ (1 + (1 : ℝ) / 2)) := by
  let ν : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let f : ℕ → Bool → ℝ := fun k q ↦ if q then (((k + 1 : ℕ) : ℝ) ^ (-(4 : ℝ))) ^ (2 : ℝ) else 0
  have hfm (k : ℕ) : AEMeasurable (f k) ν := Measurable.of_discrete.aemeasurable
  have hint (k : ℕ) : ∫⁻ q, ENNReal.ofReal (f k q) ∂ν ≤
      ENNReal.ofReal (1 * (((k + 1 : ℕ) : ℝ) ^ (-(4 / (1 : ℝ)))) ^ (1 + (1 : ℝ))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bernoulliMeasure _ _ _ _)
      (ae_of_all _ fun q ↦ by dsimp [f]; split_ifs <;> positivity), integral_bernoulliMeasure]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [f, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_zero, add_zero, one_mul,
      show -(4 / (1 : ℝ)) = (-4 : ℝ) by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
    have hpos : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) ^ (2 : ℝ) := by positivity
    linarith
  exact ⟨ν, f, inferInstance, hfm, hint,
    ae_eventually_inter_le_of_schur_integral zero_lt_one hfm hint,
    ae_exists_pos_forall_le_of_schur_integral zero_lt_one hfm hint⟩

end PaperLib.ProbabilityTheory
