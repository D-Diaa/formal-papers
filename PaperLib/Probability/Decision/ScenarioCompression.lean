/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Prod

/-!
# General Nonconvex Scenario Compression Bounds

Out-of-sample violation probability bounds for sample-based decision rules admitting a support
subsample (compression scheme), following Campi, Garatti, and Ramponi (2018), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Violation probability (`PaperLib.ProbabilityTheory.violationProb`)**: real-valued probability
  $V(\theta) = \mathbb{P}\{\delta \in \Delta \mid (\theta, \delta) \notin C\}$ with boundary
  simplifications, monotonicity, measurability, and complement identity.
- **General scenario compression bound (`PaperLib.ProbabilityTheory.scenario_compression_bound`)**:
  for any probability space $(\Delta, \mathbb{P})$, safe set $C \subseteq \Theta \times \Delta$,
  and measurable family of subsample decision maps $g_K : (K \to \Delta) \to \Theta$ over
  subsets $K \subseteq \mathrm{Fin}\,M$, the product-measure probability that a full-sample
  decision $\hat{\theta}(\mathcal{S})$ satisfies all $M$ seen samples, coincides with
  $g_{I(\mathcal{S})}(\mathcal{S}|_{I(\mathcal{S})})$ on a support subsample $I(\mathcal{S})$,
  and exceeds violation threshold $\varepsilon(|I(\mathcal{S})|)$ is bounded above by
  $\sum_{k=0}^{M-1} \binom{M}{k} (1 - \varepsilon(k))^{M - k}$ whenever $\varepsilon(k) \le 1$
  for $k < M$ and $\varepsilon(M) \ge 1$.
- **Measurable, existential, and ordered-subsample corollaries**:
  `PaperLib.ProbabilityTheory.scenario_compression_bound_of_measurable`,
  `PaperLib.ProbabilityTheory.scenario_compression_bound_of_exists_subsample`, and
  `PaperLib.ProbabilityTheory.scenario_compression_bound_ordered`.
- **Explicit Campi–Garatti–Ramponi risk schedule
  (`PaperLib.ProbabilityTheory.scenarioRiskSchedule`)**: closed-form schedule
  $\varepsilon(k) = 1 - (\beta / (M \binom{M}{k}))^{1/(M - k)}$ for $k < M$ and
  $\varepsilon(k) = 1$ for $k \ge M$, exact sum identity equal to $\beta$, and explicit
  $\beta$-confidence bound `PaperLib.ProbabilityTheory.scenario_compression_bound_explicit`.
- **Base-case and sharpness results**: empty-support base case
  `PaperLib.ProbabilityTheory.scenario_compression_empty_support_bound` and
  `PaperLib.ProbabilityTheory.scenario_compression_sharpness_at_card_eq_M` proving that the
  boundary condition $\varepsilon(M) \ge 1$ cannot be relaxed on atomless distributions.

## Main definitions

* `PaperLib.ProbabilityTheory.violationProb`: out-of-sample constraint violation probability
  `P.real {δ | (θ, δ) ∉ C}`.
* `PaperLib.ProbabilityTheory.scenarioRiskSchedule`: explicit Campi–Garatti–Ramponi confidence
  risk threshold schedule.

## Main results

* `PaperLib.ProbabilityTheory.violationProb_nonneg`,
  `PaperLib.ProbabilityTheory.violationProb_le_one`,
  `PaperLib.ProbabilityTheory.violationProb_anti`,
  `PaperLib.ProbabilityTheory.measureReal_safe_eq_one_sub_violationProb`,
  `PaperLib.ProbabilityTheory.measurable_violationProb`: basic bounds, complement law, and
  measurability of violation probability.
* `PaperLib.ProbabilityTheory.scenario_compression_bound`,
  `PaperLib.ProbabilityTheory.scenario_compression_bound_of_measurable`,
  `PaperLib.ProbabilityTheory.scenario_compression_bound_of_exists_subsample`,
  `PaperLib.ProbabilityTheory.scenario_compression_bound_ordered`: general nonconvex scenario
  compression bounds.
* `PaperLib.ProbabilityTheory.scenarioRiskSchedule_mem_Icc`,
  `PaperLib.ProbabilityTheory.sum_choose_mul_one_sub_scenarioRiskSchedule_eq`,
  `PaperLib.ProbabilityTheory.scenario_compression_bound_explicit`: explicit $\beta$-confidence
  schedule properties and tail bound.
* `PaperLib.ProbabilityTheory.scenario_compression_empty_support_bound`,
  `PaperLib.ProbabilityTheory.scenario_compression_sharpness_at_card_eq_M`: empty-support base
  case and sharpness at cardinality `M`.

## References

* M. C. Campi, S. Garatti, and F. A. Ramponi, "A General Scenario Theory for Nonconvex
  Optimization and Decision Making", *IEEE Transactions on Automatic Control* **63**(12) (2018),
  4388–4402, DOI `10.1109/tac.2018.2808446`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, DOI `10.1093/acprof:oso/9780199535255.001.0001`.
* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*, SIAM, 2009,
  DOI `10.1137/1.9780898718751`.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PaperLib

namespace ProbabilityTheory

/-! ### Violation Probability -/

section ViolationProb

variable {Θ Δ : Type*} [MeasurableSpace Δ]

/-- Out-of-sample constraint violation probability
$V(\theta) = \mathbb{P}\{\delta \in \Delta \mid (\theta, \delta) \notin C\}$. -/
@[expose] noncomputable def violationProb (P : Measure Δ) (C : Set (Θ × Δ)) (θ : Θ) : ℝ :=
  P.real {δ : Δ | (θ, δ) ∉ C}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.violationProb`. -/
theorem violationProb_def (P : Measure Δ) (C : Set (Θ × Δ)) (θ : Θ) :
    violationProb P C θ = P.real {δ : Δ | (θ, δ) ∉ C} := rfl

/-- Full safe set has zero violation probability. -/
@[simp, grind =] lemma violationProb_univ (P : Measure Δ) (θ : Θ) :
    violationProb P Set.univ θ = 0 := by
  simp [violationProb]

/-- Empty safe set has violation probability `1` under a probability measure. -/
@[simp, grind =] lemma violationProb_empty (P : Measure Δ) [IsProbabilityMeasure P] (θ : Θ) :
    violationProb P ∅ θ = 1 := by
  simp [violationProb]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.violationProb`. -/
theorem violationProb_nonneg (P : Measure Δ) (C : Set (Θ × Δ)) (θ : Θ) :
    0 ≤ violationProb P C θ :=
  measureReal_nonneg

/-- Unit upper bound on `PaperLib.ProbabilityTheory.violationProb` under a probability measure. -/
theorem violationProb_le_one (P : Measure Δ) [IsProbabilityMeasure P] (C : Set (Θ × Δ)) (θ : Θ) :
    violationProb P C θ ≤ 1 := by
  rw [violationProb, Measure.real, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- Antitonicity of `PaperLib.ProbabilityTheory.violationProb` in the safe set `C`. -/
@[gcongr] theorem violationProb_anti (P : Measure Δ) [IsFiniteMeasure P] {C₁ C₂ : Set (Θ × Δ)}
    (hC : C₁ ⊆ C₂) (θ : Θ) :
    violationProb P C₂ θ ≤ violationProb P C₁ θ :=
  measureReal_mono (fun _ hδ h₁ ↦ hδ (hC h₁))

/-- Complement identity expressing the safe-set probability as `1 - violationProb P C θ`. -/
theorem measureReal_safe_eq_one_sub_violationProb (P : Measure Δ) [IsProbabilityMeasure P]
    {C : Set (Θ × Δ)} {θ : Θ} (hC : MeasurableSet {δ : Δ | (θ, δ) ∈ C}) :
    P.real {δ : Δ | (θ, δ) ∈ C} = 1 - violationProb P C θ := by
  have hcompl := probReal_compl_eq_one_sub (μ := P) hC
  have hceq : ({δ : Δ | (θ, δ) ∈ C})ᶜ = {δ : Δ | (θ, δ) ∉ C} := rfl
  rw [hceq] at hcompl
  linarith [violationProb_def P C θ]

/-- Measurability of `ω ↦ violationProb P C (g ω)` from joint measurability of
`(ω, δ) ↦ (g ω, δ) ∈ C`. -/
theorem measurable_violationProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Δ) [SFinite P] {C : Set (Θ × Δ)} {g : Ω → Θ}
    (hgC : MeasurableSet {p : Ω × Δ | (g p.1, p.2) ∈ C}) :
    Measurable (fun ω ↦ violationProb P C (g ω)) := by
  simp only [violationProb, Measure.real_def]
  exact (measurable_measure_prodMk_left (ν := P) hgC.compl).ennreal_toReal

/-- Measurability of `violationProb P C` when `Θ` is a measurable space and `C` is measurable. -/
@[fun_prop] theorem measurable_violationProb_of_measurable [MeasurableSpace Θ]
    (P : Measure Δ) [SFinite P] {C : Set (Θ × Δ)} (hC : MeasurableSet C) :
    Measurable (violationProb P C) :=
  measurable_violationProb P (hC.preimage (measurable_fst.prodMk measurable_snd))

end ViolationProb

/-! ### Private Combinatorial and Product-Measure Helpers -/

private lemma sum_finset_card_eq_range_choose (M : ℕ) (f : ℕ → ℝ) :
    (∑ K : Finset (Fin M), f K.card) =
      ∑ k ∈ Finset.range (M + 1), (Nat.choose M k : ℝ) * f k := by
  have hmaps : ∀ K ∈ (Finset.univ : Finset (Finset (Fin M))), K.card ∈ Finset.range (M + 1) := by
    intro K _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using K.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun K : Finset (Fin M) ↦ f K.card)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfib : (Finset.univ : Finset (Finset (Fin M))).filter (fun K ↦ K.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin M)) := by
    ext K; simp
  rw [hfib, Finset.sum_congr rfl fun K hK ↦ by rw [(Finset.mem_powersetCard.mp hK).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_finset_erase_univ_card_eq (M : ℕ) (f : ℕ → ℝ) :
    (∑ K ∈ (Finset.univ : Finset (Finset (Fin M))).erase Finset.univ, f K.card) =
      ∑ k ∈ Finset.range M, (Nat.choose M k : ℝ) * f k := by
  have hfull := sum_finset_card_eq_range_choose M f
  rw [← Finset.add_sum_erase Finset.univ (fun K : Finset (Fin M) ↦ f K.card)
    (Finset.mem_univ Finset.univ), Finset.card_univ, Fintype.card_fin,
    Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hfull
  linarith

private lemma subset_pi_prob_le_pow {Θ Δ : Type*} [MeasurableSpace Δ] (P : Measure Δ)
    [IsProbabilityMeasure P] {M : ℕ} (C : Set (Θ × Δ))
    (g : (K : Finset (Fin M)) → (K → Δ) → Θ)
    (K : Finset (Fin M))
    (hRK : MeasurableSet {q : (K → Δ) × Δ | (g K q.1, q.2) ∈ C})
    {ε_k : ℝ} (hε_le : ε_k ≤ 1) :
    (Measure.pi fun _ : Fin M ↦ P).real
      {S : Fin M → Δ |
        (∀ j : Fin M, j ∉ K → (g K (fun i : K ↦ S i.1), S j) ∈ C) ∧
        ε_k < violationProb P C (g K (fun i : K ↦ S i.1))} ≤
      (1 - ε_k) ^ (M - K.card) := by
  classical
  -- Step 1: Rewrite the event via the measure-preserving coordinate split `Δ^M ≃ Δ^K × Δ^{Kᶜ}`.
  let p : Fin M → Prop := fun j ↦ j ∈ K
  let RK : Set (({j : Fin M // p j} → Δ) × Δ) := {q | (g K q.1, q.2) ∈ C}
  have hviol_meas : Measurable (fun u : {j : Fin M // p j} → Δ ↦ violationProb P C (g K u)) :=
    measurable_violationProb P hRK
  let AK : Set ({j : Fin M // p j} → Δ) :=
    {u : {j : Fin M // p j} → Δ | ε_k < violationProb P C (g K u)}
  have hAK : MeasurableSet AK := measurableSet_Ioi.preimage hviol_meas
  let FK : Set (({j : Fin M // p j} → Δ) × ({j : Fin M // ¬ p j} → Δ)) :=
    (AK ×ˢ Set.univ) ∩ ⋂ j : {j : Fin M // ¬ p j}, {w | (w.1, w.2 j) ∈ RK}
  have hFK : MeasurableSet FK := by
    refine (hAK.prod MeasurableSet.univ).inter (MeasurableSet.iInter fun j ↦ ?_)
    exact hRK.preimage (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M ↦ Δ) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin M ↦ P) p
  have hpre : {S : Fin M → Δ |
        (∀ j : Fin M, j ∉ K → (g K (fun i : K ↦ S i.1), S j) ∈ C) ∧
        ε_k < violationProb P C (g K (fun i : K ↦ S i.1))} = e ⁻¹' FK := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, FK, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ, and_true, Set.mem_iInter, AK, RK, e, p,
      MeasurableEquiv.piEquivPiSubtypeProd_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun j ↦ h1 j.1 j.2⟩, fun ⟨h2, h1⟩ ↦ ⟨fun j hj ↦ h1 ⟨j, hj⟩, h2⟩⟩
  have hcard : Fintype.card {j : Fin M // ¬ p j} = M - K.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe K]
  have hpow_nonneg : 0 ≤ (1 - ε_k) ^ (M - K.card) := pow_nonneg (sub_nonneg.mpr hε_le) _
  -- Step 2: Bound each `Δ^{Kᶜ}` fiber by `(1 - ε_k) ^ (M - K.card)` using product independence.
  have hfiber : ∀ u : {j : Fin M // p j} → Δ,
      (Measure.pi fun _ : {j : Fin M // ¬ p j} ↦ P) (Prod.mk u ⁻¹' FK) ≤
        ENNReal.ofReal ((1 - ε_k) ^ (M - K.card)) := by
    intro u
    by_cases hu : u ∈ AK
    · have hslice : Prod.mk u ⁻¹' FK =
          Set.univ.pi (fun _ : {j : Fin M // ¬ p j} ↦ {δ : Δ | (g K u, δ) ∈ C}) := by
        ext v; simp [FK, hu, RK]
      rw [hslice, Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, hcard]
      have hSu_meas : MeasurableSet {δ : Δ | (g K u, δ) ∈ C} :=
        hRK.preimage measurable_prodMk_left
      have hSu_real : P.real {δ : Δ | (g K u, δ) ∈ C} = 1 - violationProb P C (g K u) :=
        measureReal_safe_eq_one_sub_violationProb P hSu_meas
      have hSu_eq : P {δ : Δ | (g K u, δ) ∈ C} =
          ENNReal.ofReal (1 - violationProb P C (g K u)) := by
        rw [← hSu_real, ofReal_measureReal]
      rw [hSu_eq, ← ENNReal.ofReal_pow (by linarith [violationProb_le_one P C (g K u)])]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (by linarith [violationProb_le_one P C (g K u)]) ?_ _)
      have hu_gt : ε_k < violationProb P C (g K u) := hu
      linarith
    · have hslice : Prod.mk u ⁻¹' FK = ∅ := by
        ext v; simp [FK, hu]
      rw [hslice, measure_empty]
      simp
  -- Step 3: Integrate the fiber bound over `Δ^K` via Tonelli's theorem.
  rw [hpre, Measure.real_def]
  dsimp only [e]
  rw [hmp.measure_preimage hFK.nullMeasurableSet, Measure.prod_apply hFK]
  refine (ENNReal.toReal_le_of_le_ofReal hpow_nonneg ?_).trans_eq rfl
  exact (lintegral_mono hfiber).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

/-! ### General Nonconvex Scenario Compression Theorems -/

/-- **General nonconvex scenario compression bound** (Campi–Garatti–Ramponi 2018, Theorem 1):
for any probability space `(Δ, P)`, constraint set `C : Set (Θ × Δ)`, and measurable family of
subsample decision maps `g K : (K → Δ) → Θ`, the product-measure probability that a full-sample
decision `θHat S` satisfies all `M` samples, coincides with `g (I S)` on the support subsample
`I S`, and has out-of-sample violation probability strictly exceeding `ε (I S).card` is bounded
above by `∑ k ∈ Finset.range M, (M.choose k : ℝ) * (1 - ε k) ^ (M - k)`. -/
theorem scenario_compression_bound {Θ Δ : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] (M : ℕ) (C : Set (Θ × Δ))
    (g : (K : Finset (Fin M)) → (K → Δ) → Θ)
    (hg : ∀ K : Finset (Fin M), MeasurableSet {p : (K → Δ) × Δ | (g K p.1, p.2) ∈ C})
    (θHat : (Fin M → Δ) → Θ) (I : (Fin M → Δ) → Finset (Fin M))
    {ε : ℕ → ℝ} (hε_le : ∀ k < M, ε k ≤ 1) (hεM : 1 ≤ ε M) :
    (Measure.pi fun _ : Fin M ↦ P).real
      {S : Fin M → Δ |
        (∀ j : Fin M, (θHat S, S j) ∈ C) ∧
        θHat S = g (I S) (fun i : I S ↦ S i.1) ∧
        ε (I S).card < violationProb P C (θHat S)} ≤
      ∑ k ∈ Finset.range M, (Nat.choose M k : ℝ) * (1 - ε k) ^ (M - k) := by
  classical
  -- Step 1: Cover the bad event by proper-subset events `EK K` (`K ≠ Finset.univ`).
  let μM : Measure (Fin M → Δ) := Measure.pi fun _ : Fin M ↦ P
  let EK : Finset (Fin M) → Set (Fin M → Δ) := fun K ↦
    {S : Fin M → Δ |
      (∀ j : Fin M, j ∉ K → (g K (fun i : K ↦ S i.1), S j) ∈ C) ∧
      ε K.card < violationProb P C (g K (fun i : K ↦ S i.1))}
  let Fset : Finset (Finset (Fin M)) := Finset.univ.erase Finset.univ
  have hsub : {S : Fin M → Δ |
        (∀ j : Fin M, (θHat S, S j) ∈ C) ∧
        θHat S = g (I S) (fun i : I S ↦ S i.1) ∧
        ε (I S).card < violationProb P C (θHat S)} ⊆
      ⋃ K ∈ Fset, EK K := by
    intro S ⟨hfeas, hcomp, hgt⟩
    refine Set.mem_biUnion (x := I S) ?_ ?_
    · refine Finset.mem_erase.mpr ⟨fun hK ↦ ?_, Finset.mem_univ _⟩
      have hcard : (I S).card = M := by rw [hK, Finset.card_univ, Fintype.card_fin]
      linarith [violationProb_le_one P C (θHat S), hcard ▸ hεM]
    · refine ⟨fun j _ ↦ ?_, ?_⟩
      · rw [← hcomp]; exact hfeas j
      · rw [← hcomp]; exact hgt
  -- Step 2: Apply union bound, fiberwise product estimates, and binomial grouping.
  calc
    μM.real {S : Fin M → Δ |
          (∀ j : Fin M, (θHat S, S j) ∈ C) ∧
          θHat S = g (I S) (fun i : I S ↦ S i.1) ∧
          ε (I S).card < violationProb P C (θHat S)}
      ≤ μM.real (⋃ K ∈ Fset, EK K) := measureReal_mono hsub (measure_ne_top μM _)
    _ ≤ ∑ K ∈ Fset, μM.real (EK K) := measureReal_biUnion_finset_le Fset EK
    _ ≤ ∑ K ∈ Fset, (1 - ε K.card) ^ (M - K.card) := by
        refine Finset.sum_le_sum fun K hK ↦ ?_
        have hKne : K ≠ Finset.univ := (Finset.mem_erase.mp hK).1
        have hlt : K.card < M := by
          have hle : K.card ≤ M := by simpa using K.card_le_univ
          refine lt_of_le_of_ne hle fun heq ↦ hKne (Finset.eq_univ_of_card K ?_)
          simpa using heq
        exact subset_pi_prob_le_pow P C g K (hg K) (hε_le K.card hlt)
    _ = ∑ k ∈ Finset.range M, (Nat.choose M k : ℝ) * (1 - ε k) ^ (M - k) :=
        sum_finset_erase_univ_card_eq M (fun k ↦ (1 - ε k) ^ (M - k))

/-- Measurable-space specialization of `PaperLib.ProbabilityTheory.scenario_compression_bound`
when seen-sample feasibility and support-subsample compression hold everywhere. -/
theorem scenario_compression_bound_of_measurable {Θ Δ : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] (M : ℕ) {C : Set (Θ × Δ)} (hC : MeasurableSet C)
    {g : (K : Finset (Fin M)) → (K → Δ) → Θ} (hg : ∀ K : Finset (Fin M), Measurable (g K))
    {θHat : (Fin M → Δ) → Θ} {I : (Fin M → Δ) → Finset (Fin M)}
    (hfeas : ∀ (S : Fin M → Δ) (j : Fin M), (θHat S, S j) ∈ C)
    (hcomp : ∀ S : Fin M → Δ, θHat S = g (I S) (fun i : I S ↦ S i.1))
    {ε : ℕ → ℝ} (hε_le : ∀ k < M, ε k ≤ 1) (hεM : 1 ≤ ε M) :
    (Measure.pi fun _ : Fin M ↦ P).real
      {S : Fin M → Δ | ε (I S).card < violationProb P C (θHat S)} ≤
      ∑ k ∈ Finset.range M, (Nat.choose M k : ℝ) * (1 - ε k) ^ (M - k) := by
  have hgC : ∀ K : Finset (Fin M), MeasurableSet {p : (K → Δ) × Δ | (g K p.1, p.2) ∈ C} :=
    fun K ↦ hC.preimage ((hg K).comp measurable_fst |>.prodMk measurable_snd)
  have heq : {S : Fin M → Δ | ε (I S).card < violationProb P C (θHat S)} =
      {S : Fin M → Δ |
        (∀ j : Fin M, (θHat S, S j) ∈ C) ∧
        θHat S = g (I S) (fun i : I S ↦ S i.1) ∧
        ε (I S).card < violationProb P C (θHat S)} := by
    ext S; exact ⟨fun h ↦ ⟨hfeas S, hcomp S, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  rw [heq]
  exact scenario_compression_bound P M C g hgC θHat I hε_le hεM

/-- Existential support-subsample specialization of
`PaperLib.ProbabilityTheory.scenario_compression_bound`: whenever `k S` is the cardinality of some
support subsample `K : Finset (Fin M)` on which `g K (S|_K)` reproduces `θHat S`, the scenario
compression bound holds. -/
theorem scenario_compression_bound_of_exists_subsample {Θ Δ : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] (M : ℕ) {C : Set (Θ × Δ)} (hC : MeasurableSet C)
    {g : (K : Finset (Fin M)) → (K → Δ) → Θ} (hg : ∀ K : Finset (Fin M), Measurable (g K))
    {θHat : (Fin M → Δ) → Θ} {k : (Fin M → Δ) → ℕ}
    (hfeas : ∀ (S : Fin M → Δ) (j : Fin M), (θHat S, S j) ∈ C)
    (hsub : ∀ S : Fin M → Δ,
      ∃ K : Finset (Fin M), K.card = k S ∧ θHat S = g K (fun i : K ↦ S i.1))
    {ε : ℕ → ℝ} (hε_le : ∀ j < M, ε j ≤ 1) (hεM : 1 ≤ ε M) :
    (Measure.pi fun _ : Fin M ↦ P).real
      {S : Fin M → Δ | ε (k S) < violationProb P C (θHat S)} ≤
      ∑ j ∈ Finset.range M, (Nat.choose M j : ℝ) * (1 - ε j) ^ (M - j) := by
  classical
  let I : (Fin M → Δ) → Finset (Fin M) := fun S ↦ (hsub S).choose
  have hI_card : ∀ S : Fin M → Δ, (I S).card = k S := fun S ↦ (hsub S).choose_spec.1
  have hI_comp : ∀ S : Fin M → Δ, θHat S = g (I S) (fun i : I S ↦ S i.1) :=
    fun S ↦ (hsub S).choose_spec.2
  have heq : {S : Fin M → Δ | ε (k S) < violationProb P C (θHat S)} =
      {S : Fin M → Δ | ε (I S).card < violationProb P C (θHat S)} := by
    ext S; simp [hI_card S]
  rw [heq]
  exact scenario_compression_bound_of_measurable P M hC hg hfeas hI_comp hε_le hεM

/-- Ordered-subsample specialization of `PaperLib.ProbabilityTheory.scenario_compression_bound` for
a family of measurable decision rules `A : (k : ℕ) → (Fin k → Δ) → Θ` evaluated along increasing
subsequences `j_1 < ⋯ < j_k` via `Finset.orderEmbOfFin`. -/
theorem scenario_compression_bound_ordered {Θ Δ : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] (M : ℕ) {C : Set (Θ × Δ)} (hC : MeasurableSet C)
    {A : (k : ℕ) → (Fin k → Δ) → Θ} (hA : ∀ k : ℕ, Measurable (A k))
    {θHat : (Fin M → Δ) → Θ} {I : (Fin M → Δ) → Finset (Fin M)}
    (hfeas : ∀ (S : Fin M → Δ) (j : Fin M), (θHat S, S j) ∈ C)
    (hcomp : ∀ S : Fin M → Δ,
      θHat S = A (I S).card (fun i : Fin (I S).card ↦ S ((I S).orderEmbOfFin rfl i)))
    {ε : ℕ → ℝ} (hε_le : ∀ k < M, ε k ≤ 1) (hεM : 1 ≤ ε M) :
    (Measure.pi fun _ : Fin M ↦ P).real
      {S : Fin M → Δ | ε (I S).card < violationProb P C (θHat S)} ≤
      ∑ k ∈ Finset.range M, (Nat.choose M k : ℝ) * (1 - ε k) ^ (M - k) := by
  let g : (K : Finset (Fin M)) → (K → Δ) → Θ :=
    fun K u ↦ A K.card
      (fun i : Fin K.card ↦ u ⟨K.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem K rfl i⟩)
  have hg : ∀ K : Finset (Fin M), Measurable (g K) := fun K ↦
    (hA K.card).comp (measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply (⟨K.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem K rfl i⟩ : K))
  exact scenario_compression_bound_of_measurable P M hC hg hfeas hcomp hε_le hεM

/-! ### Explicit Campi–Garatti–Ramponi Risk Schedule -/

/-- Explicit Campi–Garatti–Ramponi risk threshold schedule
$\varepsilon(k) = 1 - (\beta / (M \binom{M}{k}))^{1/(M - k)}$ for $k < M$ and $\varepsilon(k) = 1$
for $k \ge M$. -/
@[expose] noncomputable def scenarioRiskSchedule (M : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  if k < M then
    1 - (β / ((M : ℝ) * (Nat.choose M k : ℝ))) ^ ((1 : ℝ) / ((M - k : ℕ) : ℝ))
  else 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.scenarioRiskSchedule`. -/
theorem scenarioRiskSchedule_def (M : ℕ) (β : ℝ) (k : ℕ) :
    scenarioRiskSchedule M β k =
      if k < M then
        1 - (β / ((M : ℝ) * (Nat.choose M k : ℝ))) ^ ((1 : ℝ) / ((M - k : ℕ) : ℝ))
      else 1 := rfl

/-- Boundary simplification of `PaperLib.ProbabilityTheory.scenarioRiskSchedule` for `M ≤ k`. -/
@[simp, grind =] lemma scenarioRiskSchedule_of_ge {M k : ℕ} {β : ℝ} (hk : M ≤ k) :
    scenarioRiskSchedule M β k = 1 := by
  simp [scenarioRiskSchedule, not_lt.mpr hk]

/-- Evaluation of `PaperLib.ProbabilityTheory.scenarioRiskSchedule` at `k = M`. -/
theorem scenarioRiskSchedule_self (M : ℕ) (β : ℝ) :
    scenarioRiskSchedule M β M = 1 :=
  scenarioRiskSchedule_of_ge le_rfl

/-- Explicit formula for `PaperLib.ProbabilityTheory.scenarioRiskSchedule` on `k < M`. -/
theorem scenarioRiskSchedule_of_lt {M k : ℕ} {β : ℝ} (hk : k < M) :
    scenarioRiskSchedule M β k =
      1 - (β / ((M : ℝ) * (Nat.choose M k : ℝ))) ^ ((1 : ℝ) / ((M - k : ℕ) : ℝ)) := by
  simp [scenarioRiskSchedule, hk]

/-- For `0 < M` and `β ∈ (0, 1]`, `scenarioRiskSchedule M β k` lies in `[0, 1]` for all `k`. -/
theorem scenarioRiskSchedule_mem_Icc {M : ℕ} {β : ℝ} (hM : 0 < M) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (k : ℕ) :
    scenarioRiskSchedule M β k ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hk : k < M
  · rw [scenarioRiskSchedule_of_lt hk]
    have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hch_ge : (1 : ℝ) ≤ (Nat.choose M k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hk.le)
    have hden_ge : (1 : ℝ) ≤ (M : ℝ) * (Nat.choose M k : ℝ) := by nlinarith
    have hr_pos : 0 < β / ((M : ℝ) * (Nat.choose M k : ℝ)) := by positivity
    have hr_le : β / ((M : ℝ) * (Nat.choose M k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hp_nonneg : 0 ≤ (1 : ℝ) / ((M - k : ℕ) : ℝ) := by positivity
    have hrpow_nonneg : 0 ≤ (β / ((M : ℝ) * (Nat.choose M k : ℝ))) ^
        ((1 : ℝ) / ((M - k : ℕ) : ℝ)) := Real.rpow_nonneg hr_pos.le _
    have hrpow_le : (β / ((M : ℝ) * (Nat.choose M k : ℝ))) ^
        ((1 : ℝ) / ((M - k : ℕ) : ℝ)) ≤ 1 := Real.rpow_le_one hr_pos.le hr_le hp_nonneg
    exact ⟨sub_nonneg.mpr hrpow_le, sub_le_self 1 hrpow_nonneg⟩
  · rw [scenarioRiskSchedule_of_ge (not_lt.mp hk)]
    exact ⟨zero_le_one, le_rfl⟩

/-- Exact Campi–Garatti–Ramponi confidence identity: for `0 < M` and `0 ≤ β`,
$\sum_{k=0}^{M-1} \binom{M}{k} (1 - \varepsilon(k))^{M - k} = \beta$. -/
theorem sum_choose_mul_one_sub_scenarioRiskSchedule_eq {M : ℕ} {β : ℝ}
    (hM : 0 < M) (hβ : 0 ≤ β) :
    (∑ k ∈ Finset.range M,
      (Nat.choose M k : ℝ) * (1 - scenarioRiskSchedule M β k) ^ (M - k)) = β := by
  have hterm : ∀ k ∈ Finset.range M,
      (Nat.choose M k : ℝ) * (1 - scenarioRiskSchedule M β k) ^ (M - k) = β / (M : ℝ) := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    rw [scenarioRiskSchedule_of_lt hk_lt, sub_sub_cancel]
    have hr_nonneg : 0 ≤ β / ((M : ℝ) * (Nat.choose M k : ℝ)) := by positivity
    have hdiff_ne : ((M - k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt hk_lt).ne'
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_nonneg, one_div_mul_cancel hdiff_ne,
      Real.rpow_one]
    have hch_ne : (Nat.choose M k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk_lt.le).ne'
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp [hch_ne, hM_ne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  exact mul_div_cancel₀ β hM_ne

/-- Explicit $\beta$-confidence scenario compression bound using
`PaperLib.ProbabilityTheory.scenarioRiskSchedule`. -/
theorem scenario_compression_bound_explicit {Θ Δ : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] {M : ℕ} (hM : 0 < M)
    {C : Set (Θ × Δ)} (hC : MeasurableSet C)
    {g : (K : Finset (Fin M)) → (K → Δ) → Θ} (hg : ∀ K : Finset (Fin M), Measurable (g K))
    {θHat : (Fin M → Δ) → Θ} {I : (Fin M → Δ) → Finset (Fin M)}
    (hfeas : ∀ (S : Fin M → Δ) (j : Fin M), (θHat S, S j) ∈ C)
    (hcomp : ∀ S : Fin M → Δ, θHat S = g (I S) (fun i : I S ↦ S i.1))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (Measure.pi fun _ : Fin M ↦ P).real
      {S : Fin M → Δ | scenarioRiskSchedule M β (I S).card < violationProb P C (θHat S)} ≤ β := by
  refine (scenario_compression_bound_of_measurable P M hC hg hfeas hcomp
    (fun k _ ↦ (scenarioRiskSchedule_mem_Icc hM hβ0 hβ1 k).2)
    (by simp)).trans_eq ?_
  exact sum_choose_mul_one_sub_scenarioRiskSchedule_eq hM hβ0.le

/-! ### Base-Case and Sharpness Results -/

/-- **Empty-support base case**: for a data-independent decision rule `θ₀` (`I S = ∅`) that is
feasible on all `M` scenarios, the probability of violating `ε₀ < V(θ₀)` is at most
`(1 - ε₀) ^ M` whenever `ε₀ ≤ 1`. -/
theorem scenario_compression_empty_support_bound {Θ Δ : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P] (M : ℕ) (C : Set (Θ × Δ)) (θ₀ : Θ)
    (hC : MeasurableSet {δ : Δ | (θ₀, δ) ∈ C}) {ε₀ : ℝ} (hε₀ : ε₀ ≤ 1) :
    (Measure.pi fun _ : Fin M ↦ P).real
      {S : Fin M → Δ | (∀ j : Fin M, (θ₀, S j) ∈ C) ∧ ε₀ < violationProb P C θ₀} ≤
      (1 - ε₀) ^ M := by
  let g : (K : Finset (Fin M)) → (K → Δ) → Θ := fun _ _ ↦ θ₀
  have hg : ∀ K : Finset (Fin M), MeasurableSet {p : (K → Δ) × Δ | (g K p.1, p.2) ∈ C} := by
    intro K
    exact hC.preimage measurable_snd
  have h := subset_pi_prob_le_pow P C g ∅ (hg ∅) hε₀
  simpa using h

/-- **Sharpness of the boundary condition `1 ≤ ε M`**: on `Δ = ℝ` equipped with the uniform
probability measure on `[0, 1]` and `Θ = Fin M → ℝ` with `C = {(v, δ) | ∃ j : Fin M, δ = v j}`,
the empirical-support rule `θHat S = S` (`I S = Finset.univ`) is feasible on every seen sample
yet satisfies `violationProb P C (θHat S) = 1` everywhere. Consequently, whenever `ε M < 1`,
the violation event `{S | ε (I S).card < violationProb P C (θHat S)}` has full probability `1`. -/
theorem scenario_compression_sharpness_at_card_eq_M {M : ℕ}
    {ε : ℕ → ℝ} (hεM : ε M < 1) :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let C : Set ((Fin M → ℝ) × ℝ) := {p | ∃ j : Fin M, p.2 = p.1 j}
    let θHat : (Fin M → ℝ) → (Fin M → ℝ) := id
    let I : (Fin M → ℝ) → Finset (Fin M) := fun _ ↦ Finset.univ
    (∀ (S : Fin M → ℝ) (j : Fin M), (θHat S, S j) ∈ C) ∧
    (Measure.pi fun _ : Fin M ↦ P).real
      {S : Fin M → ℝ | ε (I S).card < violationProb P C (θHat S)} = 1 := by
  classical
  dsimp only
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hμprob : IsProbabilityMeasure
      (Measure.pi fun _ : Fin M ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    Measure.pi.instIsProbabilityMeasure _
  refine ⟨fun S j ↦ ⟨j, rfl⟩, ?_⟩
  have hevent : {S : Fin M → ℝ |
        ε (Finset.univ : Finset (Fin M)).card <
          violationProb (volume.restrict (Set.Icc (0 : ℝ) 1))
            {p : (Fin M → ℝ) × ℝ | ∃ j : Fin M, p.2 = p.1 j} S} = Set.univ := by
    ext S
    simp only [Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fin, Set.mem_univ, iff_true]
    have hcomp_eq : {δ : ℝ | (S, δ) ∉ {p : (Fin M → ℝ) × ℝ | ∃ j : Fin M, p.2 = p.1 j}} =
        (Set.range S)ᶜ := by
      ext δ; simp [eq_comm]
    have hrange_fin : (Set.range S).Finite := Set.finite_range S
    have hrange_meas : MeasurableSet (Set.range S) := hrange_fin.measurableSet
    have hrange_null : (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.range S) = 0 := by
      rw [measureReal_eq_zero_iff]
      exact le_bot_iff.mp
        ((Measure.restrict_apply_le _ _).trans_eq (hrange_fin.measure_zero volume))
    have hviol1 : violationProb (volume.restrict (Set.Icc (0 : ℝ) 1))
        {p : (Fin M → ℝ) × ℝ | ∃ j : Fin M, p.2 = p.1 j} S = 1 := by
      rw [violationProb_def, hcomp_eq, probReal_compl_eq_one_sub hrange_meas, hrange_null,
        sub_zero]
    linarith
  simp only [id_eq]
  rw [hevent, probReal_univ]

end ProbabilityTheory

end PaperLib
