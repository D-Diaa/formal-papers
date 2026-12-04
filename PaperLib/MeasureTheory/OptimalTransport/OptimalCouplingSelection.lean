module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Measurable Selection of Optimal Wasserstein Couplings

On a complete separable metric Borel space $E$ and for any finite exponent $1 \le p < \infty$, the
set $K_p(\mu, \nu) \subseteq \mathcal{P}_p(E \times E)$ of optimal $p$-Wasserstein couplings
between $\mu, \nu \in \mathcal{P}_p(E)$ is nonempty and compact, and its graph in
$\mathcal{P}_p(E) \times \mathcal{P}_p(E) \times \mathcal{P}_p(E \times E)$ is closed. Combining
sequential stability of optimal transport plans with uniform $p$-moment tail bounds shows that
the correspondence $(\mu, \nu) \mapsto K_p(\mu, \nu)$ sends closed sets in
$\mathcal{P}_p(E \times E)$ to closed lower preimages in $\mathcal{P}_p(E) \times \mathcal{P}_p(E)$,
hence is Effros measurable. Applying Kuratowski–Ryll-Nardzewski measurable selection yields a
Borel measurable selector
$\kappa : \mathcal{P}_p(E) \times \mathcal{P}_p(E) \to \mathcal{P}_p(E \times E)$ with
$\kappa(\mu, \nu) \in K_p(\mu, \nu)$ for all $\mu, \nu \in \mathcal{P}_p(E)$.

## Main declarations

- `OptimalTransport.optimalWassersteinCouplings`,
  `OptimalTransport.optimalWassersteinCouplings_def`,
  `OptimalTransport.mem_optimalWassersteinCouplings_iff`: the set of optimal $p$-Wasserstein
  couplings in `TauCeti.WassersteinSpace p (E × E)`.
- `OptimalTransport.optimalWassersteinCouplings_nonempty`: existence of an optimal coupling in
  `TauCeti.WassersteinSpace p (E × E)` for `1 ≤ p < ∞`.
- `OptimalTransport.isClosed_graph_optimalWassersteinCouplings`,
  `OptimalTransport.isCompact_optimalWassersteinCouplings`: closedness of the optimal-coupling
  graph and compactness of each optimal-coupling fiber in `TauCeti.WassersteinSpace p (E × E)`.
- `OptimalTransport.isClosed_preimage_optimalWassersteinCouplings`,
  `OptimalTransport.isEffrosMeasurable_optimalWassersteinCouplings`: closedness of lower
  preimages of closed sets and Effros measurability of the optimal-coupling correspondence.
- `OptimalTransport.exists_measurable_optimalWassersteinCoupling`,
  `OptimalTransport.optimalWassersteinCouplingSelector`,
  `OptimalTransport.optimalWassersteinCouplingSelector_spec`,
  `OptimalTransport.measurable_optimalWassersteinCouplingSelector`,
  `OptimalTransport.optimalWassersteinCouplingSelector_mem`: existence and canonical extraction of a
  Borel measurable optimal coupling selector.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace OptimalTransport

universe u

section Defs

variable {E : Type u} [PseudoEMetricSpace E] [MeasurableSpace E]

/-- The set of optimal $p$-Wasserstein couplings between `μ` and `ν` in
`TauCeti.WassersteinSpace p (E × E)`, minimizing `∫⁻ z, edist z.1 z.2 ^ p.toReal ∂γ` over all
couplings of `μ` and `ν`. -/
@[expose] def optimalWassersteinCouplings (p : ℝ≥0∞) (μ ν : WassersteinSpace p E) :
    Set (WassersteinSpace p (E × E)) :=
  {γ : WassersteinSpace p (E × E) |
    IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal)
      ((γ : ProbabilityMeasure (E × E)) : Measure (E × E))
      ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E)}

/-- Definitional unfolding of `OptimalTransport.optimalWassersteinCouplings`. -/
lemma optimalWassersteinCouplings_def (p : ℝ≥0∞) (μ ν : WassersteinSpace p E) :
    optimalWassersteinCouplings p μ ν =
      {γ : WassersteinSpace p (E × E) |
        IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal)
          ((γ : ProbabilityMeasure (E × E)) : Measure (E × E))
          ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E)} :=
  rfl

/-- Membership characterization for `OptimalTransport.optimalWassersteinCouplings`. -/
@[simp, grind =]
lemma mem_optimalWassersteinCouplings_iff {p : ℝ≥0∞} {μ ν : WassersteinSpace p E}
    {γ : WassersteinSpace p (E × E)} :
    γ ∈ optimalWassersteinCouplings p μ ν ↔
      IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal)
        ((γ : ProbabilityMeasure (E × E)) : Measure (E × E))
        ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) :=
  Iff.rfl

end Defs

section OptimalCouplings

variable {E : Type u} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
private lemma hasFiniteMoment_prod_of_isCoupling {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ ν : WassersteinSpace p E} {π : Measure (E × E)}
    (hπ : IsCoupling π ((μ : ProbabilityMeasure E) : Measure E)
      ((ν : ProbabilityMeasure E) : Measure E)) :
    HasFiniteMoment p π := by
  obtain ⟨x₀⟩ := (μ : ProbabilityMeasure E).nonempty
  have h1 : eLpNorm (fun z : E × E ↦ edist x₀ z.1) p π =
      eLpNorm (fun x : E ↦ edist x₀ x) p ((μ : ProbabilityMeasure E) : Measure E) := by
    rw [← hπ.fst_eq, Measure.fst]
    exact (eLpNorm_map_measure (μ := π) (f := Prod.fst) (g := fun x : E ↦ edist x₀ x)
      measurable_edist_right.aestronglyMeasurable measurable_fst.aemeasurable).symm
  have h2 : eLpNorm (fun z : E × E ↦ edist x₀ z.2) p π =
      eLpNorm (fun y : E ↦ edist x₀ y) p ((ν : ProbabilityMeasure E) : Measure E) := by
    rw [← hπ.snd_eq, Measure.snd]
    exact (eLpNorm_map_measure (μ := π) (f := Prod.snd) (g := fun y : E ↦ edist x₀ y)
      measurable_edist_right.aestronglyMeasurable measurable_snd.aemeasurable).symm
  have htri : eLpNorm (fun z : E × E ↦ edist (x₀, x₀) z) p π ≤
      eLpNorm (fun z : E × E ↦ edist x₀ z.1) p π +
        eLpNorm (fun z : E × E ↦ edist x₀ z.2) p π := by
    calc eLpNorm (fun z : E × E ↦ edist (x₀, x₀) z) p π
        ≤ eLpNorm (fun z : E × E ↦ edist x₀ z.1 + edist x₀ z.2) p π := by
          refine eLpNorm_mono_eNorm
            (hf := (measurable_edist_right (x := (x₀, x₀))).aestronglyMeasurable) fun z ↦ ?_
          simp only [eNorm_eq_self, Prod.edist_eq, max_le_iff]
          exact ⟨le_add_of_nonneg_right zero_le, le_add_of_nonneg_left zero_le⟩
      _ ≤ eLpNorm (fun z : E × E ↦ edist x₀ z.1) p π +
            eLpNorm (fun z : E × E ↦ edist x₀ z.2) p π :=
          eLpNorm_add_le Fact.out
  have hlt1 : eLpNorm (fun x : E ↦ edist x₀ x) p ((μ : ProbabilityMeasure E) : Measure E) < ∞ :=
    (μ.hasFiniteMoment.memLp (x := x₀) measurable_edist_right.aestronglyMeasurable).eLpNorm_lt_top
  have hlt2 : eLpNorm (fun y : E ↦ edist x₀ y) p ((ν : ProbabilityMeasure E) : Measure E) < ∞ :=
    (ν.hasFiniteMoment.memLp (x := x₀) measurable_edist_right.aestronglyMeasurable).eLpNorm_lt_top
  exact hasFiniteMoment_def.2 ⟨(x₀, x₀),
    lt_of_le_of_lt (htri.trans_eq (by rw [h1, h2])) (ENNReal.add_lt_top.2 ⟨hlt1, hlt2⟩)⟩

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma setLIntegral_prod_tail_le_of_isCoupling {q : ℝ} (hq : 0 < q) (x₀ : E)
    {R₁ R₂ : ℝ≥0} {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsCoupling π μ ν) {s : Set (E × E)}
    (hs : ∀ z ∈ s, max R₁ R₂ ≤ nndist (x₀, x₀) z) :
    ∫⁻ z in s, edist (x₀, x₀) z ^ q ∂π ≤
      (2 : ℝ≥0∞) ^ q * 2 *
        ((∫⁻ x in {x : E | R₁ ≤ nndist x₀ x}, edist x₀ x ^ q ∂μ) +
         (∫⁻ y in {y : E | R₂ ≤ nndist x₀ y}, edist x₀ y ^ q ∂ν)) := by
  let R : ℝ≥0 := max R₁ R₂
  let S₁ : Set (E × E) := Prod.fst ⁻¹' {x : E | R ≤ nndist x₀ x}
  let S₂ : Set (E × E) := Prod.snd ⁻¹' {y : E | R ≤ nndist x₀ y}
  have hm_r : MeasurableSet {x : E | R ≤ nndist x₀ x} :=
    (isClosed_le continuous_const (continuous_const.nndist continuous_id)).measurableSet
  have hm₁ : MeasurableSet S₁ := measurable_fst hm_r
  have hm₂ : MeasurableSet S₂ := measurable_snd hm_r
  have hmax_nn : ∀ z : E × E, nndist (x₀, x₀) z = max (nndist x₀ z.1) (nndist x₀ z.2) := by
    intro z
    ext
    simp [Prod.dist_eq]
  have hsub : s ⊆ S₁ ∪ S₂ := by
    intro z hzs
    have hmax : R ≤ max (nndist x₀ z.1) (nndist x₀ z.2) := by
      simpa only [R, hmax_nn] using hs z hzs
    rcases le_total (nndist x₀ z.1) (nndist x₀ z.2) with h12 | h21
    · exact Or.inr (hmax.trans (max_eq_right h12).le)
    · exact Or.inl (hmax.trans (max_eq_left h21).le)
  have hpoint : ∀ z : E × E,
      (S₁ ∪ S₂).indicator (fun w ↦ edist (x₀, x₀) w ^ q) z ≤
        (2 : ℝ≥0∞) ^ q * 2 *
          (S₁.indicator (fun w ↦ edist x₀ w.1 ^ q) z +
           S₂.indicator (fun w ↦ edist x₀ w.2 ^ q) z) := by
    intro z
    by_cases hzu : z ∈ S₁ ∪ S₂
    · simp only [indicator_of_mem hzu]
      have hpow : edist (x₀, x₀) z ^ q ≤
          (2 : ℝ≥0∞) ^ q * max (edist x₀ z.1 ^ q) (edist x₀ z.2 ^ q) := by
        calc edist (x₀, x₀) z ^ q
            ≤ (2 * max (edist x₀ z.1) (edist x₀ z.2)) ^ q := by
              refine ENNReal.rpow_le_rpow ?_ hq.le
              rw [Prod.edist_eq, two_mul]
              exact le_add_of_nonneg_left zero_le
          _ = (2 : ℝ≥0∞) ^ q * max (edist x₀ z.1) (edist x₀ z.2) ^ q :=
              ENNReal.mul_rpow_of_nonneg _ _ hq.le
          _ = (2 : ℝ≥0∞) ^ q * max (edist x₀ z.1 ^ q) (edist x₀ z.2 ^ q) := by
              congr 1
              rcases le_total (edist x₀ z.1) (edist x₀ z.2) with h | h
              · rw [max_eq_right h, max_eq_right (ENNReal.rpow_le_rpow h hq.le)]
              · rw [max_eq_left h, max_eq_left (ENNReal.rpow_le_rpow h hq.le)]
      rcases hzu with hzS₁ | hzS₂
      · rcases le_total (edist x₀ z.1) (edist x₀ z.2) with h12 | h21
        · have hzS₂ : z ∈ S₂ := by
            simp only [S₁, S₂, mem_preimage, mem_ofPred_eq] at hzS₁ ⊢
            have hn12 : nndist x₀ z.1 ≤ nndist x₀ z.2 := by
              simpa only [edist_nndist, ENNReal.coe_le_coe] using h12
            exact hzS₁.trans hn12
          calc edist (x₀, x₀) z ^ q
              ≤ (2 : ℝ≥0∞) ^ q * edist x₀ z.2 ^ q := by
                refine hpow.trans (mul_le_mul_right ?_ _)
                rw [max_eq_right (ENNReal.rpow_le_rpow h12 hq.le)]
            _ ≤ (2 : ℝ≥0∞) ^ q * (2 * edist x₀ z.2 ^ q) := by
                refine mul_le_mul_right ?_ _
                rw [two_mul]
                exact le_add_of_nonneg_left zero_le
            _ = (2 : ℝ≥0∞) ^ q * 2 * (0 + S₂.indicator (fun w ↦ edist x₀ w.2 ^ q) z) := by
                rw [indicator_of_mem hzS₂, zero_add, mul_assoc]
            _ ≤ (2 : ℝ≥0∞) ^ q * 2 *
                  (S₁.indicator (fun w ↦ edist x₀ w.1 ^ q) z +
                   S₂.indicator (fun w ↦ edist x₀ w.2 ^ q) z) := by
                gcongr
                exact zero_le
        · calc edist (x₀, x₀) z ^ q
              ≤ (2 : ℝ≥0∞) ^ q * edist x₀ z.1 ^ q := by
                refine hpow.trans (mul_le_mul_right ?_ _)
                rw [max_eq_left (ENNReal.rpow_le_rpow h21 hq.le)]
            _ ≤ (2 : ℝ≥0∞) ^ q * (2 * edist x₀ z.1 ^ q) := by
                refine mul_le_mul_right ?_ _
                rw [two_mul]
                exact le_add_of_nonneg_left zero_le
            _ = (2 : ℝ≥0∞) ^ q * 2 * (S₁.indicator (fun w ↦ edist x₀ w.1 ^ q) z + 0) := by
                rw [indicator_of_mem hzS₁, add_zero, mul_assoc]
            _ ≤ (2 : ℝ≥0∞) ^ q * 2 *
                  (S₁.indicator (fun w ↦ edist x₀ w.1 ^ q) z +
                   S₂.indicator (fun w ↦ edist x₀ w.2 ^ q) z) := by
                gcongr
                exact zero_le
      · rcases le_total (edist x₀ z.1) (edist x₀ z.2) with h12 | h21
        · calc edist (x₀, x₀) z ^ q
              ≤ (2 : ℝ≥0∞) ^ q * edist x₀ z.2 ^ q := by
                refine hpow.trans (mul_le_mul_right ?_ _)
                rw [max_eq_right (ENNReal.rpow_le_rpow h12 hq.le)]
            _ ≤ (2 : ℝ≥0∞) ^ q * (2 * edist x₀ z.2 ^ q) := by
                refine mul_le_mul_right ?_ _
                rw [two_mul]
                exact le_add_of_nonneg_left zero_le
            _ = (2 : ℝ≥0∞) ^ q * 2 * (0 + S₂.indicator (fun w ↦ edist x₀ w.2 ^ q) z) := by
                rw [indicator_of_mem hzS₂, zero_add, mul_assoc]
            _ ≤ (2 : ℝ≥0∞) ^ q * 2 *
                  (S₁.indicator (fun w ↦ edist x₀ w.1 ^ q) z +
                   S₂.indicator (fun w ↦ edist x₀ w.2 ^ q) z) := by
                gcongr
                exact zero_le
        · have hzS₁ : z ∈ S₁ := by
            simp only [S₁, S₂, mem_preimage, mem_ofPred_eq] at hzS₂ ⊢
            have hn21 : nndist x₀ z.2 ≤ nndist x₀ z.1 := by
              simpa only [edist_nndist, ENNReal.coe_le_coe] using h21
            exact hzS₂.trans hn21
          calc edist (x₀, x₀) z ^ q
              ≤ (2 : ℝ≥0∞) ^ q * edist x₀ z.1 ^ q := by
                refine hpow.trans (mul_le_mul_right ?_ _)
                rw [max_eq_left (ENNReal.rpow_le_rpow h21 hq.le)]
            _ ≤ (2 : ℝ≥0∞) ^ q * (2 * edist x₀ z.1 ^ q) := by
                refine mul_le_mul_right ?_ _
                rw [two_mul]
                exact le_add_of_nonneg_left zero_le
            _ = (2 : ℝ≥0∞) ^ q * 2 * (S₁.indicator (fun w ↦ edist x₀ w.1 ^ q) z + 0) := by
                rw [indicator_of_mem hzS₁, add_zero, mul_assoc]
            _ ≤ (2 : ℝ≥0∞) ^ q * 2 *
                  (S₁.indicator (fun w ↦ edist x₀ w.1 ^ q) z +
                   S₂.indicator (fun w ↦ edist x₀ w.2 ^ q) z) := by
                gcongr
                exact zero_le
    · simp only [indicator_of_notMem hzu, zero_le]
  have hint1 : ∫⁻ z in S₁, edist x₀ z.1 ^ q ∂π ≤
      ∫⁻ x in {x : E | R₁ ≤ nndist x₀ x}, edist x₀ x ^ q ∂μ := by
    have hmap := setLIntegral_map (μ := π) (f := fun x : E ↦ edist x₀ x ^ q) hm_r
      (ENNReal.continuous_rpow_const.measurable.comp measurable_edist_right) measurable_fst
    rw [← hπ.fst_eq, Measure.fst]
    refine hmap.symm.trans_le (lintegral_mono_set fun x hx ↦ ?_)
    exact (le_max_left R₁ R₂).trans hx
  have hint2 : ∫⁻ z in S₂, edist x₀ z.2 ^ q ∂π ≤
      ∫⁻ y in {y : E | R₂ ≤ nndist x₀ y}, edist x₀ y ^ q ∂ν := by
    have hmap := setLIntegral_map (μ := π) (f := fun y : E ↦ edist x₀ y ^ q) hm_r
      (ENNReal.continuous_rpow_const.measurable.comp measurable_edist_right) measurable_snd
    rw [← hπ.snd_eq, Measure.snd]
    refine hmap.symm.trans_le (lintegral_mono_set fun y hy ↦ ?_)
    exact (le_max_right R₁ R₂).trans hy
  have hm_f1 : Measurable fun w : E × E ↦ edist x₀ w.1 ^ q :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_edist_right.comp measurable_fst)
  have hm_f2 : Measurable fun w : E × E ↦ edist x₀ w.2 ^ q :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_edist_right.comp measurable_snd)
  calc ∫⁻ z in s, edist (x₀, x₀) z ^ q ∂π
      ≤ ∫⁻ z in S₁ ∪ S₂, edist (x₀, x₀) z ^ q ∂π := lintegral_mono_set hsub
    _ = ∫⁻ z, (S₁ ∪ S₂).indicator (fun w ↦ edist (x₀, x₀) w ^ q) z ∂π :=
        (lintegral_indicator (hm₁.union hm₂) _).symm
    _ ≤ ∫⁻ z, (2 : ℝ≥0∞) ^ q * 2 *
          (S₁.indicator (fun w ↦ edist x₀ w.1 ^ q) z +
           S₂.indicator (fun w ↦ edist x₀ w.2 ^ q) z) ∂π :=
        lintegral_mono hpoint
    _ = (2 : ℝ≥0∞) ^ q * 2 *
          ((∫⁻ z, S₁.indicator (fun w ↦ edist x₀ w.1 ^ q) z ∂π) +
           (∫⁻ z, S₂.indicator (fun w ↦ edist x₀ w.2 ^ q) z ∂π)) := by
        rw [← lintegral_add_left (hm_f1.indicator hm₁)]
        exact lintegral_const_mul _ ((hm_f1.indicator hm₁).add (hm_f2.indicator hm₂))
    _ ≤ (2 : ℝ≥0∞) ^ q * 2 *
          ((∫⁻ x in {x : E | R₁ ≤ nndist x₀ x}, edist x₀ x ^ q ∂μ) +
           (∫⁻ y in {y : E | R₂ ≤ nndist x₀ y}, edist x₀ y ^ q ∂ν)) := by
        rw [lintegral_indicator hm₁, lintegral_indicator hm₂]
        exact mul_le_mul_right (add_le_add hint1 hint2) _

/-- For any finite exponent `1 ≤ p < ∞` and any `μ, ν : WassersteinSpace p E`, the set of optimal
$p$-Wasserstein couplings `optimalWassersteinCouplings p μ ν` is nonempty. -/
theorem optimalWassersteinCouplings_nonempty {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ ν : WassersteinSpace p E) :
    (optimalWassersteinCouplings p μ ν).Nonempty := by
  have := hp
  obtain ⟨π, hπ⟩ := exists_isOptimalCoupling_edist_rpow
    ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) p.toReal
  have hπprob : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  let πpm : ProbabilityMeasure (E × E) := ⟨π, hπprob⟩
  have hmom : HasFiniteMoment p (πpm : Measure (E × E)) :=
    hasFiniteMoment_prod_of_isCoupling hπ.toIsCoupling
  refine ⟨WassersteinSpace.mk πpm hmom, ?_⟩
  rw [mem_optimalWassersteinCouplings_iff, WassersteinSpace.coe_mk]
  exact hπ

/-- **Closedness of the optimal-coupling graph**: for `1 ≤ p < ∞`, the set of triples
`(μ, ν, γ)` with `γ ∈ optimalWassersteinCouplings p μ ν` is closed in
`WassersteinSpace p E × WassersteinSpace p E × WassersteinSpace p (E × E)`. -/
theorem isClosed_graph_optimalWassersteinCouplings {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsClosed {q : WassersteinSpace p E × WassersteinSpace p E × WassersteinSpace p (E × E) |
      q.2.2 ∈ optimalWassersteinCouplings p q.1 q.2.1} := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have heq : {q : WassersteinSpace p E × WassersteinSpace p E × WassersteinSpace p (E × E) |
      q.2.2 ∈ optimalWassersteinCouplings p q.1 q.2.1} =
      ({q | (q.2.2 : ProbabilityMeasure (E × E)).map Prod.fst = (q.1 : ProbabilityMeasure E)} ∩
       {q | (q.2.2 : ProbabilityMeasure (E × E)).map Prod.snd =
         (q.2.1 : ProbabilityMeasure E)}) ∩
      {q | ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂
          ((q.2.2 : ProbabilityMeasure (E × E)) : Measure (E × E)) ≤
        edist q.1 q.2.1 ^ p.toReal} := by
    ext ⟨μ, ν, γ⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_optimalWassersteinCouplings_iff]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact ProbabilityMeasure.toMeasure_injective h.toIsCoupling.fst_eq
      · exact ProbabilityMeasure.toMeasure_injective h.toIsCoupling.snd_eq
      · rw [h.lintegral_eq, WassersteinSpace.edist_def,
          wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp]
    · rintro ⟨⟨hfst, hsnd⟩, hcost⟩
      have hcoup : IsCoupling ((γ : ProbabilityMeasure (E × E)) : Measure (E × E))
          ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) :=
        ⟨congrArg ProbabilityMeasure.toMeasure hfst, congrArg ProbabilityMeasure.toMeasure hsnd⟩
      refine ⟨hcoup, le_antisymm ?_ (transportCost_le_lintegral hcoup _)⟩
      rwa [← wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp,
        ← WassersteinSpace.edist_def]
  rw [heq]
  have hcont_fst : Continuous fun q : WassersteinSpace p E × WassersteinSpace p E ×
      WassersteinSpace p (E × E) ↦ (q.2.2 : ProbabilityMeasure (E × E)).map Prod.fst :=
    (ProbabilityMeasure.continuous_map_of_measurable continuous_fst measurable_fst).comp
      (WassersteinSpace.continuous_toProbabilityMeasure.comp (continuous_snd.comp continuous_snd))
  have hcont_snd : Continuous fun q : WassersteinSpace p E × WassersteinSpace p E ×
      WassersteinSpace p (E × E) ↦ (q.2.2 : ProbabilityMeasure (E × E)).map Prod.snd :=
    (ProbabilityMeasure.continuous_map_of_measurable continuous_snd measurable_snd).comp
      (WassersteinSpace.continuous_toProbabilityMeasure.comp (continuous_snd.comp continuous_snd))
  have hcont_μ : Continuous fun q : WassersteinSpace p E × WassersteinSpace p E ×
      WassersteinSpace p (E × E) ↦ (q.1 : ProbabilityMeasure E) :=
    WassersteinSpace.continuous_toProbabilityMeasure.comp continuous_fst
  have hcont_ν : Continuous fun q : WassersteinSpace p E × WassersteinSpace p E ×
      WassersteinSpace p (E × E) ↦ (q.2.1 : ProbabilityMeasure E) :=
    WassersteinSpace.continuous_toProbabilityMeasure.comp (continuous_fst.comp continuous_snd)
  have hlsc : LowerSemicontinuous fun q : WassersteinSpace p E × WassersteinSpace p E ×
      WassersteinSpace p (E × E) ↦ ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂
        ((q.2.2 : ProbabilityMeasure (E × E)) : Measure (E × E)) :=
    (lowerSemicontinuous_lintegral_probabilityMeasure
      (ENNReal.continuous_rpow_const.comp continuous_edist).lowerSemicontinuous).comp
      (WassersteinSpace.continuous_toProbabilityMeasure.comp (continuous_snd.comp continuous_snd))
  have hcont_rhs : Continuous fun q : WassersteinSpace p E × WassersteinSpace p E ×
      WassersteinSpace p (E × E) ↦ edist q.1 q.2.1 ^ p.toReal :=
    ENNReal.continuous_rpow_const.comp
      (continuous_edist.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  refine ((isClosed_eq hcont_fst hcont_μ).inter (isClosed_eq hcont_snd hcont_ν)).inter ?_
  refine isSeqClosed_iff_isClosed.1 fun qs q hqs hq ↦ ?_
  have hlim_rhs : Tendsto (fun n ↦ edist (qs n).1 (qs n).2.1 ^ p.toReal) atTop
      (𝓝 (edist q.1 q.2.1 ^ p.toReal)) :=
    (hcont_rhs.tendsto q).comp hq
  have hlsc_seq : ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂
      ((q.2.2 : ProbabilityMeasure (E × E)) : Measure (E × E)) ≤
      liminf (fun n ↦ ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂
        (((qs n).2.2 : ProbabilityMeasure (E × E)) : Measure (E × E))) atTop := by
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hev : ∀ᶠ n in atTop, c < ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂
        (((qs n).2.2 : ProbabilityMeasure (E × E)) : Measure (E × E)) :=
      hq.eventually ((hlsc.isOpen_preimage c).mem_nhds hc)
    exact le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ h ↦ h.le)
  exact hlsc_seq.trans
    ((liminf_le_liminf (Eventually.of_forall hqs)).trans_eq hlim_rhs.liminf_eq)

open WassersteinSpace in
/-- **Compactness of optimal couplings**: for `1 ≤ p < ∞` and any `μ, ν : WassersteinSpace p E`,
`optimalWassersteinCouplings p μ ν` is compact in `WassersteinSpace p (E × E)`. -/
theorem isCompact_optimalWassersteinCouplings {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ ν : WassersteinSpace p E) :
    IsCompact (optimalWassersteinCouplings p μ ν) := by
  have hr : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
  obtain ⟨x₀⟩ := (μ : ProbabilityMeasure E).nonempty
  rw [isCompact_iff_isClosed_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le hp (x₀, x₀)]
  refine ⟨?_, ?_, ?_⟩
  · have hslice : optimalWassersteinCouplings p μ ν =
        (fun γ : WassersteinSpace p (E × E) ↦ (μ, ν, γ)) ⁻¹'
          {q | q.2.2 ∈ optimalWassersteinCouplings p q.1 q.2.1} := rfl
    rw [hslice]
    exact (isClosed_graph_optimalWassersteinCouplings hp).preimage
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  · refine (isTightMeasureSet_setOfPred_isCoupling
      (μ := ((μ : ProbabilityMeasure E) : Measure E))
      (ν := ((ν : ProbabilityMeasure E) : Measure E))
      isTightMeasureSet_singleton isTightMeasureSet_singleton).subset ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact (mem_optimalWassersteinCouplings_iff.1 hγ).toIsCoupling
  · intro ε hε
    set C : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p.toReal * 2
    have hCne : C ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le (by norm_num)) (by norm_num)
    have hhalf_pos : 0 < ε / (2 * C) :=
      ENNReal.div_pos hε.ne' (ENNReal.mul_ne_top (by norm_num) hCne)
    have hcl₁ : IsCompact (closure ({μ} : Set (WassersteinSpace p E))) := by
      rw [closure_singleton]
      exact isCompact_singleton
    have hcl₂ : IsCompact (closure ({ν} : Set (WassersteinSpace p E))) := by
      rw [closure_singleton]
      exact isCompact_singleton
    obtain ⟨R₁, hR₁⟩ := WassersteinSpace.exists_setLIntegral_edist_rpow_le_of_isCompact_closure
      (S := {μ}) hcl₁ x₀ hhalf_pos
    obtain ⟨R₂, hR₂⟩ := WassersteinSpace.exists_setLIntegral_edist_rpow_le_of_isCompact_closure
      (S := {ν}) hcl₂ x₀ hhalf_pos
    refine ⟨max R₁ R₂, fun γ hγ ↦ ?_⟩
    have hdouble : (2 : ℝ≥0∞) ^ p.toReal * 2 * (ε / (2 * C) + ε / (2 * C)) =
        (2 * C) * (ε / (2 * C)) := by
      dsimp only [C]
      ring
    calc ∫⁻ z in {z : E × E | max R₁ R₂ ≤ nndist (x₀, x₀) z},
            edist (x₀, x₀) z ^ p.toReal ∂
              ((γ : ProbabilityMeasure (E × E)) : Measure (E × E))
        ≤ (2 : ℝ≥0∞) ^ p.toReal * 2 *
            ((∫⁻ x in {x : E | R₁ ≤ nndist x₀ x}, edist x₀ x ^ p.toReal ∂
                ((μ : ProbabilityMeasure E) : Measure E)) +
             (∫⁻ y in {y : E | R₂ ≤ nndist x₀ y}, edist x₀ y ^ p.toReal ∂
                ((ν : ProbabilityMeasure E) : Measure E))) :=
          setLIntegral_prod_tail_le_of_isCoupling hr x₀
            (mem_optimalWassersteinCouplings_iff.1 hγ).toIsCoupling fun _ hz ↦ hz
      _ ≤ (2 : ℝ≥0∞) ^ p.toReal * 2 * (ε / (2 * C) + ε / (2 * C)) :=
          mul_le_mul_right (add_le_add (hR₁ μ rfl) (hR₂ ν rfl)) _
      _ = (2 * C) * (ε / (2 * C)) := hdouble
      _ ≤ ε := ENNReal.mul_div_le

/-- **Closedness of lower preimages of closed sets**: for `1 ≤ p < ∞` and any closed set
`F ⊆ WassersteinSpace p (E × E)`, the set of pairs `(μ, ν)` admitting an optimal coupling in `F`
is closed in `WassersteinSpace p E × WassersteinSpace p E`. -/
theorem isClosed_preimage_optimalWassersteinCouplings {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : Set (WassersteinSpace p (E × E))} (hF : IsClosed F) :
    IsClosed (SetValuedMap.preimage
      (fun q : WassersteinSpace p E × WassersteinSpace p E ↦
        optimalWassersteinCouplings p q.1 q.2) F) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hr : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
  refine isSeqClosed_iff_isClosed.1 fun qs q hqs hq ↦ ?_
  choose γs hγs_opt hγs_F using hqs
  let c : E × E → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ p.toReal
  have hc : LowerSemicontinuous c :=
    (ENNReal.continuous_rpow_const.comp continuous_edist).lowerSemicontinuous
  have hμ_tend : Tendsto (fun n ↦ (qs n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
  have hν_tend : Tendsto (fun n ↦ (qs n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
  have hμ_weak : Tendsto (fun n ↦ ((qs n).1 : ProbabilityMeasure E)) atTop
      (𝓝 (q.1 : ProbabilityMeasure E)) :=
    WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp hμ_tend
  have hν_weak : Tendsto (fun n ↦ ((qs n).2 : ProbabilityMeasure E)) atTop
      (𝓝 (q.2 : ProbabilityMeasure E)) :=
    WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp hν_tend
  have hval : limsup (fun n ↦ transportCost c (((qs n).1 : ProbabilityMeasure E) : Measure E)
      (((qs n).2 : ProbabilityMeasure E) : Measure E)) atTop ≤
      transportCost c ((q.1 : ProbabilityMeasure E) : Measure E)
        ((q.2 : ProbabilityMeasure E) : Measure E) := by
    have hcont_cost : Tendsto (fun n ↦ edist (qs n).1 (qs n).2 ^ p.toReal) atTop
        (𝓝 (edist q.1 q.2 ^ p.toReal)) :=
      (ENNReal.continuous_rpow_const.comp continuous_edist).continuousAt.tendsto.comp hq
    dsimp only [c]
    simp_rw [← wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp,
      ← WassersteinSpace.edist_def]
    exact hcont_cost.limsup_eq.le
  obtain ⟨π, φ, hφ, hπ_weak, hπ_opt⟩ := exists_isOptimalCoupling_tendsto_of_polishSpace
    (isCostLiminfStable_const hc) hval hμ_weak hν_weak (Eventually.of_forall hγs_opt)
  have hmom : HasFiniteMoment p π.toMeasure :=
    hasFiniteMoment_prod_of_isCoupling hπ_opt.toIsCoupling
  let γ : WassersteinSpace p (E × E) := WassersteinSpace.mk π hmom
  have hγ_opt : γ ∈ optimalWassersteinCouplings p q.1 q.2 := by
    rw [mem_optimalWassersteinCouplings_iff, WassersteinSpace.coe_mk]
    exact hπ_opt
  obtain ⟨x₀⟩ := (q.1 : ProbabilityMeasure E).nonempty
  have hγ_tend : Tendsto (γs ∘ φ) atTop (𝓝 γ) := by
    rw [WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral hp (x₀, x₀)]
    refine ⟨?_, ?_⟩
    · rw [WassersteinSpace.coe_mk]
      exact hπ_weak
    · rw [WassersteinSpace.coe_mk]
      refine tendsto_lintegral_edist_rpow hr hπ_weak (x₀, x₀) fun ε hε ↦ ?_
      set C : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p.toReal * 2
      have hCne : C ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le (by norm_num)) (by norm_num)
      have hhalf_pos : 0 < ε / (2 * C) :=
        ENNReal.div_pos hε.ne' (ENNReal.mul_ne_top (by norm_num) hCne)
      obtain ⟨R₁, hR₁⟩ := WassersteinSpace.exists_setLIntegral_edist_rpow_le
        (hμ_tend.comp hφ.tendsto_atTop) x₀ hhalf_pos
      obtain ⟨R₂, hR₂⟩ := WassersteinSpace.exists_setLIntegral_edist_rpow_le
        (hν_tend.comp hφ.tendsto_atTop) x₀ hhalf_pos
      refine ⟨max R₁ R₂, ?_⟩
      have hdouble : (2 : ℝ≥0∞) ^ p.toReal * 2 * (ε / (2 * C) + ε / (2 * C)) =
          (2 * C) * (ε / (2 * C)) := by
        dsimp only [C]
        ring
      filter_upwards [hR₁, hR₂] with n hn₁ hn₂
      calc ∫⁻ z in {z : E × E | max R₁ R₂ < nndist (x₀, x₀) z},
              edist (x₀, x₀) z ^ p.toReal ∂
                ((γs (φ n) : ProbabilityMeasure (E × E)) : Measure (E × E))
          ≤ (2 : ℝ≥0∞) ^ p.toReal * 2 *
              ((∫⁻ x in {x : E | R₁ ≤ nndist x₀ x}, edist x₀ x ^ p.toReal ∂
                  (((qs (φ n)).1 : ProbabilityMeasure E) : Measure E)) +
               (∫⁻ y in {y : E | R₂ ≤ nndist x₀ y}, edist x₀ y ^ p.toReal ∂
                  (((qs (φ n)).2 : ProbabilityMeasure E) : Measure E))) :=
            setLIntegral_prod_tail_le_of_isCoupling hr x₀
              (mem_optimalWassersteinCouplings_iff.1 (hγs_opt (φ n))).toIsCoupling
              fun _ hz ↦ le_of_lt hz
        _ ≤ (2 : ℝ≥0∞) ^ p.toReal * 2 * (ε / (2 * C) + ε / (2 * C)) :=
            mul_le_mul_right (add_le_add hn₁ hn₂) _
        _ = (2 * C) * (ε / (2 * C)) := hdouble
        _ ≤ ε := ENNReal.mul_div_le
  exact ⟨γ, hγ_opt, hF.mem_of_tendsto hγ_tend (Eventually.of_forall fun n ↦ hγs_F (φ n))⟩

/-- **Effros measurability of the optimal-coupling correspondence**: for `1 ≤ p < ∞`, the
set-valued map `(μ, ν) ↦ optimalWassersteinCouplings p μ ν` is Effros measurable on
`WassersteinSpace p E × WassersteinSpace p E`. -/
theorem isEffrosMeasurable_optimalWassersteinCouplings {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsEffrosMeasurable (fun q : WassersteinSpace p E × WassersteinSpace p E ↦
      optimalWassersteinCouplings p q.1 q.2) := by
  have : Fact (p ≠ ∞) := ⟨hp⟩
  rw [isEffrosMeasurable_iff]
  intro U hU
  obtain ⟨C, hC_closed, -, hCU, -⟩ := hU.exists_iUnion_isClosed
  rw [← hCU, SetValuedMap.preimage_iUnion]
  exact MeasurableSet.iUnion fun n ↦
    (isClosed_preimage_optimalWassersteinCouplings hp (hC_closed n)).measurableSet

/-- **Borel measurable selection of optimal Wasserstein couplings**: for any complete separable
metric Borel space $E$ and finite exponent `1 ≤ p < ∞`, there exists a Borel measurable map
$\kappa : \mathcal{P}_p(E) \times \mathcal{P}_p(E) \to \mathcal{P}_p(E \times E)$ selecting an
optimal $p$-Wasserstein coupling $\kappa(\mu, \nu) \in K_p(\mu, \nu)$ for every $(\mu, \nu)$. -/
theorem exists_measurable_optimalWassersteinCoupling {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ κ : WassersteinSpace p E × WassersteinSpace p E → WassersteinSpace p (E × E),
      Measurable κ ∧ ∀ q, κ q ∈ optimalWassersteinCouplings p q.1 q.2 := by
  have : Fact (p ≠ ∞) := ⟨hp⟩
  obtain ⟨κ, hκ⟩ := exists_everywhereMeasurableSelection_of_isEffrosMeasurable
    (fun q : WassersteinSpace p E × WassersteinSpace p E ↦
      optimalWassersteinCouplings_nonempty hp q.1 q.2)
    (fun q ↦ (isCompact_optimalWassersteinCouplings hp q.1 q.2).isClosed)
    (isEffrosMeasurable_optimalWassersteinCouplings hp)
  rw [isEverywhereMeasurableSelection_iff] at hκ
  exact ⟨κ, hκ.1, hκ.2⟩

/-- Canonical Borel measurable selector of optimal $p$-Wasserstein couplings on
`TauCeti.WassersteinSpace p E` for `1 ≤ p < ∞`. -/
def optimalWassersteinCouplingSelector {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    WassersteinSpace p E × WassersteinSpace p E → WassersteinSpace p (E × E) :=
  (exists_measurable_optimalWassersteinCoupling hp).choose

/-- Specification of `OptimalTransport.optimalWassersteinCouplingSelector`: it is Borel measurable
and selects an optimal $p$-Wasserstein coupling for every pair `(μ, ν)`. -/
lemma optimalWassersteinCouplingSelector_spec {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Measurable (optimalWassersteinCouplingSelector (E := E) hp) ∧
      ∀ q, optimalWassersteinCouplingSelector (E := E) hp q ∈
        optimalWassersteinCouplings p q.1 q.2 :=
  (exists_measurable_optimalWassersteinCoupling hp).choose_spec

/-- The canonical optimal coupling selector `OptimalTransport.optimalWassersteinCouplingSelector` is
Borel measurable. -/
@[fun_prop]
lemma measurable_optimalWassersteinCouplingSelector {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Measurable (optimalWassersteinCouplingSelector (E := E) hp) :=
  (optimalWassersteinCouplingSelector_spec hp).1

/-- For every `(μ, ν)`, `OptimalTransport.optimalWassersteinCouplingSelector` belongs to
`OptimalTransport.optimalWassersteinCouplings p μ ν`. -/
lemma optimalWassersteinCouplingSelector_mem {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : WassersteinSpace p E × WassersteinSpace p E) :
    optimalWassersteinCouplingSelector (E := E) hp q ∈ optimalWassersteinCouplings p q.1 q.2 :=
  (optimalWassersteinCouplingSelector_spec hp).2 q

end OptimalCouplings

end OptimalTransport
