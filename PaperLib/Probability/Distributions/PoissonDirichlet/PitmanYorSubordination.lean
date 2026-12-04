module

public import PaperLib.Probability.Distributions.PoissonDirichlet.Defs
public import PaperLib.Probability.Distributions.PoissonDirichlet.LevyTail
public import PaperLib.Probability.Distributions.PoissonDirichlet.PoissonKingman
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Gamma-Randomized Poisson–Kingman Subordination and Laplace Exponents

Gamma-randomized Poisson–Kingman mass partitions $\mathrm{PK}_r(L)$ obtained by scaling
unit-rate exponential arrival epochs $\Gamma_{n+1}$ by an independent $\mathrm{Gamma}(r, 1)$
subordinator variable $T$, together with $\alpha$-stable Laplace exponents and the Gamma
total-mass law under Pitman–Yor subordination:

1. **Gamma-randomized Poisson–Kingman distributions and processes**: normalized weights
   `pkGammaWeight L p m = L⁻¹(Γ_{m+1}(e) / t) / ∑_{k ≥ 0} L⁻¹(Γ_{k+1}(e) / t)`, law
   `pkGammaLaw r L` on `ℕ → ℝ`, random discrete measure law `pkGammaProcessLaw r L H`,
   almost-sure simplex support, strict antitonicity, invariance under
   `TauCeti.decreasingRearrangement`, and scale invariance for `alphaStableLevyTail α`.
2. **$\alpha$-stable Laplace exponent and Gamma total-mass law**: exact Laplace exponent
   `Γ(1 - α) * lam ^ α` for `alphaStableLevyTail α` and `HasLaw` showing that the total jump
   sum under `pkGammaLaw (θ / α) (genGammaLevyTail α)` follows `gammaMeasure θ 1`.

## Main declarations

- `PaperLib.ProbabilityTheory.pkGammaWeight`, `PaperLib.ProbabilityTheory.pkGammaWeight_apply`,
  `PaperLib.ProbabilityTheory.pkGammaLaw`, `PaperLib.ProbabilityTheory.pkGammaLaw_def`,
  `PaperLib.ProbabilityTheory.pkGammaProcessLaw`,
  `PaperLib.ProbabilityTheory.pkGammaProcessLaw_def`
- `PaperLib.ProbabilityTheory.isProbabilityMeasure_pkGammaLaw`,
  `PaperLib.ProbabilityTheory.ae_mem_infiniteSimplex_pkGammaLaw`,
  `PaperLib.ProbabilityTheory.ae_strictAnti_pkGammaLaw`,
  `PaperLib.ProbabilityTheory.map_decreasingRearrangement_pkGammaLaw`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_pkGammaProcessLaw`,
  `PaperLib.ProbabilityTheory.pkGammaLaw_alphaStableLevyTail_eq`
- `PaperLib.ProbabilityTheory.lintegral_one_sub_exp_alphaStableLevyTail`,
  `PaperLib.ProbabilityTheory.integral_one_sub_exp_alphaStableLevyTail`,
  `PaperLib.ProbabilityTheory.hasLaw_tsum_genGammaLevyTail_pkGamma`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Gamma-randomized Poisson–Kingman weights, laws, and processes -/

section GammaPoissonKingman

private lemma isProbabilityMeasure_expOne : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_gammaMeasure one_pos one_pos

private lemma measurable_tsum_nonneg {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n x, 0 ≤ f n x) :
    Measurable fun x ↦ ∑' n, f n x := by
  have heq : (fun x ↦ ∑' n, f n x) = fun x ↦ (∑' n : ℕ, ENNReal.ofReal (f n x)).toReal := by
    ext x
    by_cases hs : Summable fun n ↦ f n x
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf0 n x) hs,
        ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ hf0 n x)]
    · rw [tsum_eq_zero_of_not_summable hs]
      have htop : (∑' n : ℕ, ENNReal.ofReal (f n x)) = ∞ := by
        by_contra hnt
        have hst := ENNReal.summable_toReal hnt
        simp only [ENNReal.toReal_ofReal (hf0 _ _)] at hst; exact hs hst
      simp [htop]
  rw [heq]
  exact ENNReal.measurable_toReal.comp <| Measurable.tsum fun n ↦
    ENNReal.measurable_ofReal.comp (hf n)

/-- Normalized Gamma-randomized Poisson–Kingman jump weights
`L⁻¹(Γ_{m+1}(e) / t) / ∑_{k ≥ 0} L⁻¹(Γ_{k+1}(e) / t)` for Lévy tail `L : ℝ → ℝ` and pair
`p = (t, e) : ℝ × (ℕ → ℝ)`. -/
def pkGammaWeight (L : ℝ → ℝ) (p : ℝ × (ℕ → ℝ)) (m : ℕ) : ℝ :=
  levyTailInv L (expArrival p.2 m / p.1) / ∑' k : ℕ, levyTailInv L (expArrival p.2 k / p.1)

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.pkGammaWeight`. -/
@[grind =]
theorem pkGammaWeight_apply (L : ℝ → ℝ) (p : ℝ × (ℕ → ℝ)) (m : ℕ) :
    pkGammaWeight L p m =
      levyTailInv L (expArrival p.2 m / p.1) /
        ∑' k : ℕ, levyTailInv L (expArrival p.2 k / p.1) := by
  unfold pkGammaWeight; rfl

/-- Nonnegativity of `pkGammaWeight L p m` for any Lévy tail `L`. -/
theorem pkGammaWeight_nonneg {L : ℝ → ℝ} (hL : IsLevyTail L) (p : ℝ × (ℕ → ℝ)) (m : ℕ) :
    0 ≤ pkGammaWeight L p m :=
  div_nonneg (hL.levyTailInv_nonneg _) (tsum_nonneg fun _ ↦ hL.levyTailInv_nonneg _)

/-- Coordinate Borel measurability of `p ↦ pkGammaWeight L p m` for a Lévy tail `L`. -/
@[fun_prop]
theorem measurable_pkGammaWeight {L : ℝ → ℝ} (hL : IsLevyTail L) (m : ℕ) :
    Measurable fun p : ℝ × (ℕ → ℝ) ↦ pkGammaWeight L p m := by
  have hterm (k : ℕ) : Measurable fun p : ℝ × (ℕ → ℝ) ↦ levyTailInv L (expArrival p.2 k / p.1) :=
    hL.measurable_levyTailInv.comp
      ((measurable_expArrival k |>.comp measurable_snd).div measurable_fst)
  exact (hterm m).div (measurable_tsum_nonneg hterm fun _ _ ↦ hL.levyTailInv_nonneg _)

/-- Joint product Borel measurability of `pkGammaWeight L : ℝ × (ℕ → ℝ) → (ℕ → ℝ)`. -/
@[fun_prop]
theorem measurable_pkGammaWeight_pi {L : ℝ → ℝ} (hL : IsLevyTail L) :
    Measurable (pkGammaWeight L) :=
  measurable_pi_iff.mpr (measurable_pkGammaWeight hL)

/-- On positive `p.1` and positive increments `∀ k, 0 < p.2 k` with summable scaled jumps,
`pkGammaWeight L p` lies in `infiniteSimplex`. -/
theorem pkGammaWeight_mem_infiniteSimplex {L : ℝ → ℝ} (hL : IsLevyTail L)
    {p : ℝ × (ℕ → ℝ)} (hp1 : 0 < p.1) (hp2 : ∀ k, 0 < p.2 k)
    (hsum : Summable fun k : ℕ ↦ levyTailInv L (expArrival p.2 k / p.1)) :
    pkGammaWeight L p ∈ infiniteSimplex := by
  let S : ℝ := ∑' k : ℕ, levyTailInv L (expArrival p.2 k / p.1)
  have hS_pos : 0 < S := hsum.tsum_pos (fun k ↦ hL.levyTailInv_nonneg _) 0
    (hL.levyTailInv_pos (div_pos (expArrival_pos hp2 0) hp1))
  rw [mem_infiniteSimplex_iff]
  refine ⟨pkGammaWeight_nonneg hL p, ?_⟩
  have hhas : HasSum (fun m ↦ levyTailInv L (expArrival p.2 m / p.1) / S) (S / S) :=
    hsum.hasSum.div_const S
  rwa [div_self hS_pos.ne'] at hhas

/-- On positive `p.1` and positive increments `∀ k, 0 < p.2 k` with summable scaled jumps,
`pkGammaWeight L p` is strictly decreasing in `m : ℕ`. -/
theorem strictAnti_pkGammaWeight {L : ℝ → ℝ} (hL : IsLevyTail L)
    {p : ℝ × (ℕ → ℝ)} (hp1 : 0 < p.1) (hp2 : ∀ k, 0 < p.2 k)
    (hsum : Summable fun k : ℕ ↦ levyTailInv L (expArrival p.2 k / p.1)) :
    StrictAnti (pkGammaWeight L p) := by
  let S : ℝ := ∑' k : ℕ, levyTailInv L (expArrival p.2 k / p.1)
  have hS_pos : 0 < S := hsum.tsum_pos (fun k ↦ hL.levyTailInv_nonneg _) 0
    (hL.levyTailInv_pos (div_pos (expArrival_pos hp2 0) hp1))
  intro m n hmn
  exact div_lt_div_of_pos_right
    (hL.strictAntiOn_levyTailInv (div_pos (expArrival_pos hp2 m) hp1)
      (div_pos (expArrival_pos hp2 n) hp1)
      (div_lt_div_of_pos_right (strictMono_expArrival hp2 hmn) hp1)) hS_pos

/-- **Gamma-randomized Poisson–Kingman distribution** $\mathrm{PK}_r(L)$ on `ℕ → ℝ`, defined as
the law of `pkGammaWeight L` under `(gammaMeasure r 1).prod (Measure.infinitePi (expMeasure 1))`.
-/
def pkGammaLaw (r : ℝ) (L : ℝ → ℝ) : Measure (ℕ → ℝ) :=
  ((gammaMeasure r 1).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)).map (pkGammaWeight L)

/-- Defining equation for `PaperLib.ProbabilityTheory.pkGammaLaw`. -/
theorem pkGammaLaw_def (r : ℝ) (L : ℝ → ℝ) :
    pkGammaLaw r L =
      ((gammaMeasure r 1).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)).map
        (pkGammaWeight L) := by
  unfold pkGammaLaw; rfl

/-- For `0 < r` and any Lévy tail `L`, `pkGammaLaw r L` is a probability measure. -/
theorem isProbabilityMeasure_pkGammaLaw {r : ℝ} {L : ℝ → ℝ} (hr : 0 < r) (hL : IsLevyTail L) :
    IsProbabilityMeasure (pkGammaLaw r L) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let _ : IsProbabilityMeasure (gammaMeasure r 1) := isProbabilityMeasure_gammaMeasure hr one_pos
  exact ⟨by
    rw [pkGammaLaw_def,
      Measure.map_apply (measurable_pkGammaWeight_pi hL) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

private lemma ae_good_pkGamma {r : ℝ} {L : ℝ → ℝ} (hr : 0 < r) (hL : IsLevyTail L)
    (hsum : Summable fun n : ℕ ↦ levyTailInv L ((n : ℝ) + 1)) :
    ∀ᵐ p ∂((gammaMeasure r 1).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)),
      0 < p.1 ∧ (∀ k, 0 < p.2 k) ∧
        Summable fun k : ℕ ↦ levyTailInv L (expArrival p.2 k / p.1) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let _ : IsProbabilityMeasure (gammaMeasure r 1) := isProbabilityMeasure_gammaMeasure hr one_pos
  have h1 := Measure.quasiMeasurePreserving_fst (ν := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
    |>.ae (ae_pos_gammaMeasure r 1)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := gammaMeasure r 1)
    |>.ae (ae_pos_expArrival.and ae_tendsto_expArrival_div_atTop)
  filter_upwards [h1, h2] with p hp1 ⟨hp2, hdiv⟩
  exact ⟨hp1, hp2, hL.summable_levyTailInv_div_of_summable_nat hsum hp1 hdiv⟩

/-- **Almost-sure simplex support of `pkGammaLaw r L`.** Whenever `0 < r`, `IsLevyTail L`, and
`∑_{n ≥ 0} L⁻¹(n + 1) < ∞`, `pkGammaLaw r L` is supported on `infiniteSimplex`. -/
theorem ae_mem_infiniteSimplex_pkGammaLaw {r : ℝ} {L : ℝ → ℝ} (hr : 0 < r) (hL : IsLevyTail L)
    (hsum : Summable fun n : ℕ ↦ levyTailInv L ((n : ℝ) + 1)) :
    ∀ᵐ w ∂pkGammaLaw r L, w ∈ infiniteSimplex := by
  rw [pkGammaLaw_def]
  refine (ae_map_iff (measurable_pkGammaWeight_pi hL).aemeasurable
    measurableSet_infiniteSimplex).mpr ?_
  filter_upwards [ae_good_pkGamma hr hL hsum] with p ⟨hp1, hp2, hs⟩
  exact pkGammaWeight_mem_infiniteSimplex hL hp1 hp2 hs

private lemma measurableSet_strictAnti : MeasurableSet {w : ℕ → ℝ | StrictAnti w} := by
  have heq : {w : ℕ → ℝ | StrictAnti w} =
      ⋂ (m : ℕ) (n : ℕ) (_ : m < n), {w : ℕ → ℝ | w n < w m} := by
    ext w; simp [StrictAnti]
  rw [heq]
  exact .iInter fun m ↦ .iInter fun n ↦ .iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply n) (measurable_pi_apply m)

/-- **Almost-sure strict ordering under `pkGammaLaw r L`.** Whenever `0 < r`, `IsLevyTail L`, and
`∑_{n ≥ 0} L⁻¹(n + 1) < ∞`, `pkGammaLaw r L`-almost every weight sequence is strictly decreasing. -/
theorem ae_strictAnti_pkGammaLaw {r : ℝ} {L : ℝ → ℝ} (hr : 0 < r) (hL : IsLevyTail L)
    (hsum : Summable fun n : ℕ ↦ levyTailInv L ((n : ℝ) + 1)) :
    ∀ᵐ w ∂pkGammaLaw r L, StrictAnti w := by
  rw [pkGammaLaw_def]
  refine (ae_map_iff (measurable_pkGammaWeight_pi hL).aemeasurable
    measurableSet_strictAnti).mpr ?_
  filter_upwards [ae_good_pkGamma hr hL hsum] with p ⟨hp1, hp2, hs⟩
  exact strictAnti_pkGammaWeight hL hp1 hp2 hs

/-- **Rearrangement invariance of `pkGammaLaw r L`.** Whenever `0 < r`, `IsLevyTail L`, and
`∑_{n ≥ 0} L⁻¹(n + 1) < ∞`, `pkGammaLaw r L` is invariant under `TauCeti.decreasingRearrangement`.
-/
theorem map_decreasingRearrangement_pkGammaLaw {r : ℝ} {L : ℝ → ℝ} (hr : 0 < r) (hL : IsLevyTail L)
    (hsum : Summable fun n : ℕ ↦ levyTailInv L ((n : ℝ) + 1)) :
    (pkGammaLaw r L).map TauCeti.decreasingRearrangement = pkGammaLaw r L := by
  have hae : ∀ᵐ w ∂pkGammaLaw r L, TauCeti.decreasingRearrangement w = w := by
    filter_upwards [ae_mem_infiniteSimplex_pkGammaLaw hr hL hsum,
      ae_strictAnti_pkGammaLaw hr hL hsum] with w hw hanti
    exact decreasingRearrangement_of_antitone (nonneg_of_mem_infiniteSimplex hw) hanti.antitone
  exact (Measure.map_congr hae).trans Measure.map_id

/-- **Gamma-randomized Poisson–Kingman process law** on `Measure E`, obtained by pairing
`pkGammaLaw r L` weights with independent i.i.d. atom locations drawn from `H`. -/
def pkGammaProcessLaw {E : Type*} [MeasurableSpace E] (r : ℝ) (L : ℝ → ℝ) (H : Measure E) :
    Measure (Measure E) :=
  ((pkGammaLaw r L).prod (Measure.infinitePi fun _ : ℕ ↦ H)).map
    (fun q ↦ discreteSimplexMeasure q.1 q.2)

/-- Defining equation for `PaperLib.ProbabilityTheory.pkGammaProcessLaw`. -/
theorem pkGammaProcessLaw_def {E : Type*} [MeasurableSpace E] (r : ℝ) (L : ℝ → ℝ) (H : Measure E) :
    pkGammaProcessLaw r L H =
      ((pkGammaLaw r L).prod (Measure.infinitePi fun _ : ℕ ↦ H)).map
        (fun q ↦ discreteSimplexMeasure q.1 q.2) := by
  unfold pkGammaProcessLaw; rfl

/-- For `0 < r`, any Lévy tail `L`, and `[IsProbabilityMeasure H]`, `pkGammaProcessLaw r L H` is a
probability measure. -/
theorem isProbabilityMeasure_pkGammaProcessLaw {E : Type*} [MeasurableSpace E] {r : ℝ}
    {L : ℝ → ℝ} (hr : 0 < r) (hL : IsLevyTail L) (H : Measure E) [IsProbabilityMeasure H] :
    IsProbabilityMeasure (pkGammaProcessLaw r L H) := by
  let _ := isProbabilityMeasure_pkGammaLaw hr hL
  exact ⟨by
    rw [pkGammaProcessLaw_def,
      Measure.map_apply measurable_discreteSimplexMeasure MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- **Scale invariance of $\alpha$-stable weights under Gamma randomization.** For every
`0 < α < 1` and `r > 0`, `pkGammaLaw r (alphaStableLevyTail α) = poissonKingmanLaw
(alphaStableLevyTail α)`. -/
theorem pkGammaLaw_alphaStableLevyTail_eq {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    pkGammaLaw r (alphaStableLevyTail α) = poissonKingmanLaw (alphaStableLevyTail α) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let _ : IsProbabilityMeasure (gammaMeasure r 1) := isProbabilityMeasure_gammaMeasure hr one_pos
  let P_T := gammaMeasure r 1
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  have hae : pkGammaWeight (alphaStableLevyTail α) =ᵐ[P_T.prod P_E]
      (poissonKingmanWeight (alphaStableLevyTail α) ∘ Prod.snd) := by
    have h1 := Measure.quasiMeasurePreserving_fst (ν := P_E).ae (ae_pos_gammaMeasure r 1)
    have h2 := Measure.quasiMeasurePreserving_snd (μ := P_T).ae ae_pos_expArrival
    filter_upwards [h1, h2] with p ht he
    ext m
    have hterm (k : ℕ) :
        levyTailInv (alphaStableLevyTail α) (expArrival p.2 k / p.1) =
          p.1 ^ (1 / α) * levyTailInv (alphaStableLevyTail α) (expArrival p.2 k) := by
      have hk := expArrival_pos he k
      rw [levyTailInv_alphaStableLevyTail hα0 hα1 (div_pos hk ht),
        levyTailInv_alphaStableLevyTail hα0 hα1 hk,
        Real.div_rpow hk.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le, neg_div, neg_neg,
        mul_comm]
    simp only [pkGammaWeight_apply, Function.comp_apply, poissonKingmanWeight_def, hterm,
      tsum_mul_left]
    exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht _).ne'
  rw [pkGammaLaw_def, Measure.map_congr hae,
    ← Measure.map_map (measurable_poissonKingmanWeight_pi (isLevyTail_alphaStableLevyTail hα0 hα1))
      measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, poissonKingmanLaw_def]

end GammaPoissonKingman

/-! ### Section 2: Laplace exponents of the $\alpha$-stable Lévy measure and total jump mass -/

section StableLaplaceAndTotalMass

/-- **Exact `lintegral` Laplace exponent** of the $\alpha$-stable Lévy measure: for `0 < α < 1`
and `0 ≤ lam`,
`∫⁻ u, ENNReal.ofReal (1 - exp (-lam * u)) d(levyTailMeasure (alphaStableLevyTail α)) =
ENNReal.ofReal (Gamma (1 - α) * lam ^ α)`. -/
theorem lintegral_one_sub_exp_alphaStableLevyTail {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 ≤ lam) :
    ∫⁻ u, ENNReal.ofReal (1 - Real.exp (-lam * u)) ∂levyTailMeasure (alphaStableLevyTail α) =
      ENNReal.ofReal (Real.Gamma (1 - α) * lam ^ α) := by
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  let g : ℝ → ℝ := fun u ↦ if 0 < u then α * u ^ (-α - 1) else 0
  have hg_meas : Measurable g := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hg_nn (u : ℝ) : 0 ≤ g u := by dsimp [g]; split_ifs <;> positivity
  rw [levyTailMeasure_alphaStableLevyTail hα0 hα1,
    lintegral_withDensity_eq_lintegral_mul _ hg_meas.ennreal_ofReal (by fun_prop)]
  simp only [Pi.mul_apply]
  have hsplit_univ : ∫⁻ u : ℝ, ENNReal.ofReal (g u) * ENNReal.ofReal (1 - Real.exp (-lam * u)) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * u)) * g u) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u ↦ ?_
    rcases le_or_gt u 0 with hu | hu
    · simp [g, not_lt_of_ge hu]
    · have hsub_nn : 0 ≤ 1 - Real.exp (-lam * u) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le]))
      rw [indicator_of_mem (mem_Ioi.mpr hu), mul_comm (ENNReal.ofReal (g u)),
        ENNReal.ofReal_mul hsub_nn]
  rw [hsplit_univ]
  have hftc {u : ℝ} (hu : 0 < u) :
      ∫⁻ t in Ioo (0 : ℝ) lam, ENNReal.ofReal (u * Real.exp (-t * u)) =
        ENNReal.ofReal (1 - Real.exp (-lam * u)) := by
    have hderiv (t : ℝ) :
        HasDerivAt (fun v : ℝ ↦ -Real.exp (-v * u)) (u * Real.exp (-t * u)) t := by
      have h1 : HasDerivAt (fun v : ℝ ↦ -v * u) (-u) t := by
        simpa using ((hasDerivAt_id t).neg).mul_const u
      convert h1.exp.neg using 1; ring
    have hcont : Continuous fun t : ℝ ↦ u * Real.exp (-t * u) := by fun_prop
    have hint : ∫ t in (0 : ℝ)..lam, u * Real.exp (-t * u) = 1 - Real.exp (-lam * u) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hcont.intervalIntegrable _ _)]
      simp [sub_eq_add_neg, add_comm]
    rw [← hint, intervalIntegral.integral_of_le hlam, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
        (ae_of_all _ fun _ ↦ mul_nonneg hu.le (Real.exp_nonneg _))]
  let F : ℝ → ℝ → ℝ≥0∞ := fun u t ↦ ENNReal.ofReal (u * g u * Real.exp (-t * u))
  have hpm : Measurable (uncurry F) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_fst.mul (hg_meas.comp measurable_fst)).mul
        (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_fst))))
  have htonelli : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * u)) * g u) =
      ∫⁻ t in Ioo (0 : ℝ) lam, ∫⁻ u in Ioi (0 : ℝ), F u t := by
    rw [← lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := volume.restrict (Ioo (0 : ℝ) lam)) hpm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hmul (t : ℝ) : F u t = ENNReal.ofReal (g u) * ENNReal.ofReal (u * Real.exp (-t * u)) := by
      dsimp only [F]; rw [← ENNReal.ofReal_mul (hg_nn u)]; congr 1; ring
    simp_rw [hmul]
    rw [lintegral_const_mul _ (by fun_prop), hftc hu, ← ENNReal.ofReal_mul (hg_nn u), mul_comm]
  rw [htonelli]
  have hinner (t : ℝ) (ht : 0 < t) :
      ∫⁻ u in Ioi (0 : ℝ), F u t = ENNReal.ofReal (Real.Gamma (1 - α) * (α * t ^ (α - 1))) := by
    have hform (u : ℝ) (hu : 0 < u) :
        u * g u * Real.exp (-t * u) = α * (u ^ ((1 - α) - 1) * Real.exp (-t * u)) := by
      dsimp only [g]; rw [ite_eq_left hu]
      have hpow : u * u ^ (-α - 1) = u ^ ((1 - α) - 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hu]; congr 1; ring
      calc u * (α * u ^ (-α - 1)) * Real.exp (-t * u)
          = α * ((u * u ^ (-α - 1)) * Real.exp (-t * u)) := by ring
        _ = α * (u ^ ((1 - α) - 1) * Real.exp (-t * u)) := by rw [hpow]
    have hint : IntegrableOn (fun u : ℝ ↦ α * (u ^ ((1 - α) - 1) * Real.exp (-t * u))) (Ioi 0) :=
      (IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
          (s := (1 - α) - 1) (b := t) (by linarith) one_pos ht)
        (fun u _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi).const_mul α
    have hval : ∫ u in Ioi (0 : ℝ), α * (u ^ ((1 - α) - 1) * Real.exp (-t * u)) =
        Real.Gamma (1 - α) * (α * t ^ (α - 1)) := by
      rw [integral_const_mul]
      simp only [neg_mul]
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1 - α) ht,
        one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, show -(1 - α) = α - 1 by ring]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ congrArg ENNReal.ofReal (hform u hu),
      ← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun u hu ↦
          mul_nonneg hα0.le (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _))), hval]
  rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hinner t ht.1]
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [Real.zero_rpow hα0.ne']
  · have hint_ii : IntervalIntegrable (fun t : ℝ ↦ Real.Gamma (1 - α) * (α * t ^ (α - 1)))
        volume 0 lam :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1)).const_mul α
        |>.const_mul (Real.Gamma (1 - α))
    have hint_outer :
        ∫ t in Ioo (0 : ℝ) lam, Real.Gamma (1 - α) * (α * t ^ (α - 1)) =
          Real.Gamma (1 - α) * lam ^ α := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hlam_pos.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)),
        Real.zero_rpow (by linarith : α - 1 + 1 ≠ 0)]
      have hα_eq : α - 1 + 1 = α := by ring
      rw [hα_eq, sub_zero, mul_div_cancel₀ _ hα0.ne']
    rw [← hint_outer, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlam_pos.le).mp hint_ii)
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun t ht ↦
        mul_nonneg hΓ.le (mul_nonneg hα0.le (Real.rpow_nonneg ht.1.le _)))]

/-- **Exact Bochner Laplace exponent** of the $\alpha$-stable Lévy measure: for `0 < α < 1` and
`0 ≤ lam`,
`∫ u, (1 - exp (-lam * u)) d(levyTailMeasure (alphaStableLevyTail α)) = Gamma (1 - α) * lam ^ α`.
-/
theorem integral_one_sub_exp_alphaStableLevyTail {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 ≤ lam) :
    ∫ u, (1 - Real.exp (-lam * u)) ∂levyTailMeasure (alphaStableLevyTail α) =
      Real.Gamma (1 - α) * lam ^ α := by
  let μ := levyTailMeasure (alphaStableLevyTail α)
  have hnn : 0 ≤ᵐ[μ] fun u : ℝ ↦ 1 - Real.exp (-lam * u) := by
    have hcompl : μ (Ioi (0 : ℝ))ᶜ = 0 := by
      rw [compl_Ioi]; exact (isLevyTail_alphaStableLevyTail hα0 hα1).levyTailMeasure_Iic_zero
    filter_upwards [mem_ae_iff.mpr hcompl] with u (hu : 0 < u)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le]))
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop),
    lintegral_one_sub_exp_alphaStableLevyTail hα0 hα1 hlam,
    ENNReal.toReal_ofReal (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.rpow_nonneg hlam _))]

private def jumpPointProcess (L : ℝ → ℝ) (t : ℝ) (e : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ Measure.dirac (levyTailInv L (expArrival e k / t))

private def jumpTotal (L : ℝ → ℝ) (t : ℝ) (e : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, levyTailInv L (expArrival e k / t)

private lemma measurable_jumpPointProcess {L : ℝ → ℝ} (hL : IsLevyTail L) (t : ℝ) :
    Measurable (jumpPointProcess L t) := by
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  have hev (e : ℕ → ℝ) : jumpPointProcess L t e s =
      ∑' k : ℕ, s.indicator 1 (levyTailInv L (expArrival e k / t)) := by
    rw [jumpPointProcess, Measure.sum_apply _ hs]
    exact tsum_congr fun k ↦ Measure.dirac_apply' _ hs
  simp_rw [hev]
  exact Measurable.tsum fun k ↦ (measurable_const.indicator hs).comp
    (hL.measurable_levyTailInv.comp ((measurable_expArrival k).div measurable_const))

private lemma measurable_jumpTotal {L : ℝ → ℝ} (hL : IsLevyTail L) :
    Measurable fun p : ℝ × (ℕ → ℝ) ↦ jumpTotal L p.1 p.2 :=
  measurable_tsum_nonneg
    (fun k ↦ hL.measurable_levyTailInv.comp
      ((measurable_expArrival k |>.comp measurable_snd).div measurable_fst))
    (fun _ _ ↦ hL.levyTailInv_nonneg _)

private lemma isPoissonRandomMeasure_jumpPointProcess {L : ℝ → ℝ} (hL : IsLevyTail L)
    {t : ℝ} (ht : 0 < t) :
    IsPoissonRandomMeasure (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
      (jumpPointProcess L t) (ENNReal.ofReal t • levyTailMeasure L) := by
  let ψ : ℝ → ℝ := fun y ↦ levyTailInv L (y / t)
  have hψ : Measurable ψ := hL.measurable_levyTailInv.comp (measurable_id.div measurable_const)
  have hmap := isPoissonRandomMeasure_expArrival.map hψ
  have hmeas_eq : (fun e : ℕ → ℝ ↦
        (Measure.sum fun n : ℕ ↦ Measure.dirac (expArrival e n)).map ψ) =
      jumpPointProcess L t := by
    ext e s hs
    rw [Measure.map_apply hψ hs, Measure.sum_apply _ (hψ hs), jumpPointProcess,
      Measure.sum_apply _ hs]
    exact tsum_congr fun n ↦ by rw [Measure.dirac_apply' _ (hψ hs), Measure.dirac_apply' _ hs]; rfl
  have hdiv_map : ((volume : Measure ℝ).restrict (Ioi 0)).map (fun y : ℝ ↦ y / t) =
      ENNReal.ofReal t • (volume : Measure ℝ).restrict (Ioi 0) := by
    have heq_mul : (fun y : ℝ ↦ y / t) = (t⁻¹ * ·) := funext fun y ↦ by rw [div_eq_inv_mul]
    rw [heq_mul]
    ext s hs
    have hpre : (t⁻¹ * ·) ⁻¹' s ∩ Ioi (0 : ℝ) = (t⁻¹ * ·) ⁻¹' (s ∩ Ioi 0) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioi]
      exact ⟨fun ⟨hys, hy⟩ ↦ ⟨hys, mul_pos (inv_pos.mpr ht) hy⟩,
        fun ⟨hys, hy⟩ ↦ ⟨hys, pos_of_mul_pos_right hy (inv_nonneg.mpr ht.le)⟩⟩
    rw [Measure.map_apply (measurable_const_mul t⁻¹) hs, Measure.restrict_apply' measurableSet_Ioi,
      hpre, ← Measure.map_apply (measurable_const_mul t⁻¹) (hs.inter measurableSet_Ioi),
      Real.map_volume_mul_left (inv_ne_zero ht.ne'), smul_apply, smul_eq_mul, smul_apply,
      smul_eq_mul, Measure.restrict_apply' measurableSet_Ioi, inv_inv, abs_of_pos ht]
  have hint_eq : ((volume : Measure ℝ).restrict (Ioi 0)).map ψ =
      ENNReal.ofReal t • levyTailMeasure L := by
    have hm_div : Measurable fun y : ℝ ↦ y / t := by fun_prop
    have hcomp : ψ = levyTailInv L ∘ fun y : ℝ ↦ y / t := rfl
    rw [hcomp, ← Measure.map_map hL.measurable_levyTailInv hm_div,
      hdiv_map, Measure.map_smul, levyTailMeasure_def]
    exact hL.measurable_levyTailInv.aemeasurable
  rwa [hmeas_eq, hint_eq] at hmap

private lemma laplaceFunctional_jumpPointProcess {L : ℝ → ℝ} (hL : IsLevyTail L)
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).laplaceFunctional (jumpPointProcess L t) f =
      (ENNReal.expNeg (ENNReal.ofReal t *
        ∫⁻ u, 1 - (ENNReal.expNeg (f u) : ℝ≥0∞) ∂levyTailMeasure L) : ℝ≥0∞) := by
  rw [(isPoissonRandomMeasure_jumpPointProcess hL ht).laplaceFunctional_eq_expNeg hf,
    lintegral_smul_measure, smul_eq_mul]

private lemma integral_exp_neg_mul_jumpTotal_genGamma {α t lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hlam : 0 ≤ lam) :
    ∫ e, Real.exp (-lam * jumpTotal (genGammaLevyTail α) t e)
        ∂(Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) =
      Real.exp (-t * ((1 + lam) ^ α - 1)) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let L := genGammaLevyTail α
  have hL := isLevyTail_genGammaLevyTail hα0 hα1
  have hsum_nat := summable_levyTailInv_genGammaLevyTail hα0 hα1
  have hae_sum : ∀ᵐ e ∂P_E, Summable fun k : ℕ ↦ levyTailInv L (expArrival e k / t) := by
    filter_upwards [ae_tendsto_expArrival_div_atTop] with e he
    exact hL.summable_levyTailInv_div_of_summable_nat hsum_nat ht he
  have hmeas_S : Measurable (jumpTotal L t) :=
    (measurable_jumpTotal hL).comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (fun e ↦ Real.exp (-lam * jumpTotal L t e)) P_E :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun e ↦ by
      have hnn : 0 ≤ jumpTotal L t e := tsum_nonneg fun _ ↦ hL.levyTailInv_nonneg _
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      nlinarith)
  let f : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (lam * u)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)
  have hof : ENNReal.ofReal (∫ e, Real.exp (-lam * jumpTotal L t e) ∂P_E) =
      ENNReal.ofReal (Real.exp (-t * ((1 + lam) ^ α - 1))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    have hlap := laplaceFunctional_jumpPointProcess hL ht hf
    rw [Measure.laplaceFunctional_def] at hlap
    have hae_eq : (fun e : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-lam * jumpTotal L t e))) =ᵐ[P_E]
        fun e : ℕ → ℝ ↦ (ENNReal.expNeg (∫⁻ u, f u ∂jumpPointProcess L t e) : ℝ≥0∞) := by
      filter_upwards [hae_sum] with e hs
      rw [jumpPointProcess, lintegral_sum_measure]
      have hterm (k : ℕ) : ∫⁻ u, f u ∂Measure.dirac (levyTailInv L (expArrival e k / t)) =
          ENNReal.ofReal (lam * levyTailInv L (expArrival e k / t)) :=
        lintegral_dirac' _ hf
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg hlam (hL.levyTailInv_nonneg _)) (hs.mul_left lam),
        tsum_mul_left, ← jumpTotal]
      have hnn : 0 ≤ lam * jumpTotal L t e :=
        mul_nonneg hlam (tsum_nonneg fun _ ↦ hL.levyTailInv_nonneg _)
      rw [ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.expNeg_coe,
        ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _)]
      congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_nonneg _), neg_mul]
    have hsub_eq : ∫⁻ u, 1 - (ENNReal.expNeg (f u) : ℝ≥0∞) ∂levyTailMeasure L =
        ∫⁻ u, ENNReal.ofReal (1 - Real.exp (-lam * u)) ∂levyTailMeasure L := by
      refine lintegral_congr_ae ?_
      have hcompl : levyTailMeasure L (Ioi (0 : ℝ))ᶜ = 0 := by
        rw [compl_Ioi]; exact hL.levyTailMeasure_Iic_zero
      filter_upwards [mem_ae_iff.mpr hcompl] with u (hu : 0 < u)
      have hsub_nn : 0 ≤ 1 - Real.exp (-lam * u) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le]))
      dsimp only [f]
      rw [ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hlam hu.le), ENNReal.expNeg_coe,
        ENNReal.ofReal_eq_coe_nnreal hsub_nn, ← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.coe_inj]
      ext
      rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (NNReal.coe_nonneg _)))), NNReal.coe_one,
        Real.coe_toNNReal _ (Real.exp_nonneg _)]
      simp [neg_mul]
    rw [lintegral_congr_ae hae_eq, hlap, hsub_eq,
      lintegral_one_sub_exp_genGammaLevyTail hα0 hα1 hlam]
    have hsub_nn : 0 ≤ (1 + lam) ^ α - 1 :=
      sub_nonneg.mpr (Real.one_le_rpow (by linarith) hα0.le)
    rw [← ENNReal.ofReal_mul ht.le, ENNReal.ofReal_eq_coe_nnreal (mul_nonneg ht.le hsub_nn),
      ENNReal.expNeg_coe, ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _)]
    congr 1; ext
    simp [Real.coe_toNNReal _ (Real.exp_nonneg _), neg_mul]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    (Real.exp_nonneg _)).mp hof

/-- **Gamma total-mass law for Gamma-subordinated generalized gamma jumps.** For `0 < α < 1`
and `0 < θ`, under `(gammaMeasure (θ / α) 1).prod (Measure.infinitePi (expMeasure 1))`, the
total jump sum `p ↦ ∑' k : ℕ, levyTailInv (genGammaLevyTail α) (expArrival p.2 k / p.1)` has
law `gammaMeasure θ 1`. -/
theorem hasLaw_tsum_genGammaLevyTail_pkGamma {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) :
    HasLaw
      (fun p : ℝ × (ℕ → ℝ) ↦ ∑' k : ℕ, levyTailInv (genGammaLevyTail α) (expArrival p.2 k / p.1))
      (gammaMeasure θ 1)
      ((gammaMeasure (θ / α) 1).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let r := θ / α
  have hr : 0 < r := div_pos hθ hα0
  let _ : IsProbabilityMeasure (gammaMeasure r 1) := isProbabilityMeasure_gammaMeasure hr one_pos
  let _ : IsProbabilityMeasure (gammaMeasure θ 1) := isProbabilityMeasure_gammaMeasure hθ one_pos
  let P_T := gammaMeasure r 1
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let P := P_T.prod P_E
  let L := genGammaLevyTail α
  have hL := isLevyTail_genGammaLevyTail hα0 hα1
  let S : ℝ × (ℕ → ℝ) → ℝ := uncurry (jumpTotal L)
  have hS_meas : Measurable S := measurable_jumpTotal hL
  have hS_nn (p : ℝ × (ℕ → ℝ)) : 0 ≤ S p := tsum_nonneg fun _ ↦ hL.levyTailInv_nonneg _
  let μ₁ : Measure ℝ≥0 := P.map (Real.toNNReal ∘ S)
  let μ₂ : Measure ℝ≥0 := (gammaMeasure θ 1).map Real.toNNReal
  let _ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply (measurable_real_toNNReal.comp hS_meas) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hlap (lam : ℝ) (hlam : 0 ≤ lam) :
      ∫ x : ℝ≥0, Real.exp (-lam * (x : ℝ)) ∂μ₁ = ∫ x : ℝ≥0, Real.exp (-lam * (x : ℝ)) ∂μ₂ := by
    have h1 : ∫ x : ℝ≥0, Real.exp (-lam * (x : ℝ)) ∂μ₁ = ∫ p, Real.exp (-lam * S p) ∂P := by
      rw [integral_map (measurable_real_toNNReal.comp hS_meas).aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by
        dsimp only [Function.comp_apply]; rw [Real.coe_toNNReal (S p) (hS_nn p)])
    have hint : Integrable (fun p ↦ Real.exp (-lam * S p)) P :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith [hS_nn p])
    have hprod : ∫ p, Real.exp (-lam * S p) ∂P = (1 + lam) ^ (-θ) := by
      rw [integral_prod _ hint]
      have hae_t : (fun t : ℝ ↦ ∫ e, Real.exp (-lam * S (t, e)) ∂P_E) =ᵐ[P_T]
          fun t : ℝ ↦ Real.exp (-((1 + lam) ^ α - 1) * t) := by
        filter_upwards [ae_pos_gammaMeasure r 1] with t ht
        dsimp only [S, P_E, L, uncurry]
        rw [integral_exp_neg_mul_jumpTotal_genGamma hα0 hα1 ht hlam]
        congr 1; ring
      rw [integral_congr_ae hae_t]
      have hsub_nn : 0 ≤ (1 + lam) ^ α - 1 :=
        sub_nonneg.mpr (Real.one_le_rpow (by linarith) hα0.le)
      have hmgf := mgf_id_gammaMeasure hr one_pos (t := -((1 + lam) ^ α - 1)) (by linarith)
      simp only [mgf, id_eq, div_one, sub_neg_eq_add, add_sub_cancel] at hmgf
      rw [hmgf, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + lam)]
      congr 1; dsimp [r]; field_simp [hα0.ne']
    have h2 : ∫ x : ℝ≥0, Real.exp (-lam * (x : ℝ)) ∂μ₂ = (1 + lam) ^ (-θ) := by
      rw [integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
        integral_congr_ae ((ae_pos_gammaMeasure θ 1).mono fun y hy ↦ by
          rw [Real.coe_toNNReal _ hy.le])]
      have hmgf := mgf_id_gammaMeasure hθ one_pos (t := -lam) (by linarith)
      simpa [mgf, div_one, sub_neg_eq_add] using hmgf
    rw [h1, hprod, h2]
  have hμ_eq : μ₁ = μ₂ := TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq hlap
  refine ⟨hS_meas.aemeasurable, ?_⟩
  have hm_real : Measurable (NNReal.toReal : ℝ≥0 → ℝ) := by fun_prop
  have hmap_eq := congrArg (Measure.map NNReal.toReal) hμ_eq
  rw [Measure.map_map hm_real (measurable_real_toNNReal.comp hS_meas),
    Measure.map_map hm_real measurable_real_toNNReal] at hmap_eq
  have hleft : P.map (NNReal.toReal ∘ Real.toNNReal ∘ S) = P.map S :=
    Measure.map_congr (ae_of_all _ fun p ↦ Real.coe_toNNReal _ (hS_nn p))
  have hright : (gammaMeasure θ 1).map (NNReal.toReal ∘ Real.toNNReal) = gammaMeasure θ 1 :=
    (Measure.map_congr ((ae_pos_gammaMeasure θ 1).mono fun y hy ↦
      Real.coe_toNNReal _ hy.le)).trans Measure.map_id
  rwa [hleft, hright] at hmap_eq

end StableLaplaceAndTotalMass

end PaperLib.ProbabilityTheory
